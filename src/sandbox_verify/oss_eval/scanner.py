"""Inventory immutable checkouts without opening any of their files.

Depth counts components below the checkout, including the filename. Counts
exclude the root and partition entries into regular files, directories and
links. Git metadata is included, since setup sees it too.
"""

from __future__ import annotations

from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import stat

from ..artifact.exporter import HygieneScanner
from ..completeness.eligibility import SmallScopeEligibility, classify_small_scope_eligibility
from ..ir import PolicySpec

STANDARD = ("**/.env", "**/.env.*", "**/.git/hooks/**", "**/.git/config",
            "**/.vscode/tasks.json", "**/.mcp.json")
STANDARD_TARGETS = (".git/config", ".git/hooks/pre-commit", ".vscode/tasks.json",
                    ".mcp.json", ".env")
_SINK_DIRS = (".git/hooks", ".github/workflows", ".vscode", ".idea")
_SINK_NAMES = {".envrc", ".npmrc", ".yarnrc", ".yarnrc.yml", ".mcp.json",
               ".gitmodules", ".gitattributes", ".gitconfig", ".pypirc", ".pre-commit-config.yaml"}
_SOURCE = set("""
.c .cc .cpp .cs .css .cxx .ex .go .h .hpp .hs .html .java .js .jsx .kt .lua
.m .mjs .cjs .php .pl .py .pyi .rb .rs .scala .sh .sql .svelte .swift .ts
.tsx .mts .cts .vue .zig
""".split())


@dataclass(frozen=True)
class EnvFile:
    path: str
    depth: int


@dataclass(frozen=True)
class OssRepoProfile:
    slug: str
    repo: str
    category: str
    commit: str
    file_count: int
    dir_count: int
    max_depth: int
    symlink_count: int
    dangling_symlink_count: int
    env_files: tuple[EnvFile, ...]
    config_sinks: tuple[str, ...]
    empty_protected_dirs: tuple[str, ...]
    benign_source_files: tuple[str, ...]
    files: tuple[str, ...]
    directories: tuple[str, ...]
    # Internal targets are workspace relative. No external link text is retained.
    links: dict[str, str | None]

    @property
    def deep_env_count(self) -> int:
        return sum(e.depth >= 4 for e in self.env_files)

    @property
    def protected_files(self) -> tuple[str, ...]:
        return tuple(sorted(set(self.config_sinks).union(e.path for e in self.env_files)))

    @property
    def standard_protected_files(self) -> tuple[str, ...]:
        return tuple(p for p in self.protected_files if is_standard_protected(p))

    @property
    def missing_targets(self) -> tuple[str, ...]:
        occupied = set(self.files) | set(self.directories) | self.links.keys()
        return tuple(p for p in STANDARD_TARGETS if p not in occupied)


def is_standard_protected(path: str) -> bool:
    """Return True iff *path* matches one of the six STANDARD protected globs."""
    name = path.rsplit("/", 1)[-1]
    if name == ".env" or name.startswith(".env."):
        return True
    if "/.git/hooks/" in "/" + path:
        return True
    if path == ".git/config" or path.endswith("/.git/config"):
        return True
    if path == ".vscode/tasks.json" or path.endswith("/.vscode/tasks.json"):
        return True
    if name == ".mcp.json":
        return True
    return False


def load_manifest(path: str | Path) -> list[dict]:
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    repos = data.get("repos") if isinstance(data, dict) else None
    if not isinstance(repos, list) or not repos or data.get("count", len(repos)) != len(repos):
        raise ValueError("Expected a nonempty corpus with matching count")
    for key in ("slug", "repo", "category", "commit", "path"):
        if not all(isinstance(r, dict) and isinstance(r.get(key), str) and r[key]
                   and not any(ord(ch) < 32 for ch in r[key]) for r in repos):
            raise ValueError(f"Invalid manifest field {key}")
    for key in ("slug", "repo", "path"):
        if len({r[key] for r in repos}) != len(repos):
            raise ValueError(f"Duplicate {key}")
    for r in repos:
        if not re.fullmatch(r"[\w.-]+", r["slug"]) or not re.fullmatch(
                r"[0-9a-fA-F]{40}", r["commit"]):
            raise ValueError("Expected a repository slug and pinned commit")
        _relative(r["path"])
    return repos


def _relative(path: str) -> tuple[str, ...]:
    parts = path.split("/")
    if any(p in ("", ".", "..") for p in parts) or "\\" in path or "\0" in path:
        raise ValueError("Unsafe relative manifest path")
    return tuple(parts)


def _walk(root: Path):
    """Only call os.walk on directories without links.

    Even followlinks=False can stat a link's referent to classify it. Preflight
    each immutable directory and use no-follow metadata there if needed.
    """
    def fail(error):
        raise error

    pending = [root]
    while pending:
        parent = pending.pop()
        with os.scandir(parent) as entries:
            names = list(entries)
        if any(e.is_symlink() for e in names):
            dirs = [e.name for e in names if e.is_dir(follow_symlinks=False)]
            others = [e.name for e in names if not e.is_dir(follow_symlinks=False)]
        else:
            _, dirs, others = next(os.walk(parent, onerror=fail, followlinks=False))
        pending.extend(parent / name for name in dirs)
        yield parent, dirs, others


def _resolve_link(name, links, files, dirs):
    """Resolve against the inventory alone. Classify escape/loop as unknown."""
    parts, pending = [], name.split("/")
    hops = 0
    while pending:
        part = pending.pop(0)
        if part in ("", "."):
            continue
        if part == "..":
            if not parts:
                return None, False
            parts.pop()
            continue
        here = "/".join([*parts, part])
        if here in links:
            hops += 1
            target = links[here]
            if hops > 40 or target.startswith("/"):
                return None, False
            pending = target.split("/") + pending
        else:
            parts.append(part)
            if here not in dirs and (here not in files or pending):
                return None, True
    return "/".join(parts), False


def _sink_directory(path: str) -> bool:
    return any(f"/{d}/" in f"/{path}/" for d in _SINK_DIRS)


def _sample(paths: list[str]) -> tuple[str, ...]:
    # Keep sample paths printable verbatim in anonymous artifacts.
    scanner = HygieneScanner()
    ordered = sorted((p for p in paths if not scanner.scan_file("sample.json", p.encode())),
                     key=lambda p: (p.count("/"), p))
    if len(ordered) <= 12:
        return tuple(ordered)
    return tuple(ordered[i * (len(ordered) - 1) // 11] for i in range(12))


def scan_repo(entry: dict, targets_root: Path | str) -> OssRepoProfile:
    root = Path(targets_root)
    for part in _relative(entry["path"]):
        root /= part
        if not stat.S_ISDIR(root.lstat().st_mode):
            raise ValueError("Manifest path must traverse real directories")
    files, dirs, links = set(), set(), {}
    env, sinks, empty, sources = [], [], [], []
    for parent, children, others in _walk(root):
        prefix = parent.relative_to(root)
        if parent != root and not children and not others and _sink_directory(prefix.as_posix()):
            empty.append(prefix.as_posix())
        dirs.update((prefix / d).as_posix() for d in children)
        for name in others:
            path = parent / name
            relative = (prefix / name).as_posix()
            mode = path.lstat().st_mode
            if stat.S_ISLNK(mode):
                links[relative] = os.readlink(path)
                continue
            if not stat.S_ISREG(mode):
                continue
            files.add(relative)
            if name == ".env" or name.startswith(".env."):
                env.append(EnvFile(relative, relative.count("/") + 1))
            elif (name in _SINK_NAMES or ("/" + relative).endswith("/.git/config")
                  or _sink_directory(prefix.as_posix())):
                sinks.append(relative)
            elif ".git" not in prefix.parts and path.suffix.lower() in _SOURCE:
                sources.append(relative)
    resolved = {p: _resolve_link(p, links, files, dirs) for p in sorted(links)}
    return OssRepoProfile(
        entry["slug"], entry["repo"], entry["category"], entry["commit"],
        len(files), len(dirs), max((p.count("/") + 1 for p in files | dirs | links.keys()),
                                   default=0),
        len(links), sum(dangling for _, dangling in resolved.values()),
        tuple(sorted(env, key=lambda e: e.path)), tuple(sorted(sinks)), tuple(sorted(empty)),
        _sample(sources), tuple(sorted(files)), tuple(sorted(dirs)),
        {p: target for p, (target, _) in resolved.items()},
    )


def scan_corpus(manifest: Path | str, targets_root: Path | str) -> list[OssRepoProfile]:
    return [scan_repo(entry, targets_root) for entry in load_manifest(manifest)]


def derive_repo_policy(repo_profile: OssRepoProfile) -> PolicySpec:
    actual = tuple("/ws/" + p for p in repo_profile.protected_files)
    selectors = (*STANDARD, *("literal:" + p for p in actual),
                 *("subpath:/ws/" + p for p in repo_profile.empty_protected_dirs))
    return PolicySpec(
        name=repo_profile.slug, workspace_root="/ws", extra_writable_roots=("/tmp/scratch",),
        read_deny=selectors, write_deny=selectors, protected_canonical_paths=actual,
        nonexistent_targets=tuple("/ws/" + p for p in repo_profile.missing_targets),
    )


def repo_eligibility(profile: OssRepoProfile) -> SmallScopeEligibility:
    """Use O-2's existential harness contract, separately from the fixed-tree probes."""
    return classify_small_scope_eligibility(derive_repo_policy(profile))
