"""Synthetic Section 2.1 policies. All paths denote abstract component words."""

from __future__ import annotations

import json
from collections import Counter
from collections.abc import Iterable
from dataclasses import asdict, dataclass

from sandbox_verify.completeness.residuals import Glob, Literal, Selector, Subpath, as_path

BASELINE = "Literal and subpath"
RECURSIVE = "Recursive globstar"
CHOICE = "Brace and wildcard"
OVERLAP = "Allow/deny overlap"
HIERARCHY = "Deep or absent targets"
WORKSPACE = "Developer workspaces"
CATEGORIES = (BASELINE, RECURSIVE, CHOICE, OVERLAP, HIERARCHY, WORKSPACE)

_KINDS = {"Literal": Literal, "Subpath": Subpath, "Glob": Glob}
_RULES = {"ReadAllow", "ReadDeny", "WriteAllow", "WriteDeny"}


def parse_selector(text: str) -> Selector:
    """Remove just the constructor wrapper. The residual AST validates the body."""
    kind, opening, body = text.partition("(")
    if kind not in _KINDS or not opening or not body.endswith(")"):
        raise ValueError(f"invalid selector: {text!r}")
    return _KINDS[kind](body[:-1])


def pattern_depth(selectors: Iterable[Selector], roots: Iterable[str]) -> int:
    """Section 5.1 counts written components, including roots and each ** once."""
    depths = [len(as_path(root)) for root in roots]
    depths.extend(len(s.segments if isinstance(s, Glob) else s.path) for s in selectors)
    return max(depths, default=0)


@dataclass(frozen=True)
class BenchmarkPolicy:
    """The optional rule kinds label selector coordinates in declaration order.

    Depth tiers in the corpus are written depths. Existence and empty-directory
    tags describe the intended initial fixture, independent of selector metrics.
    The landlock_abi tag marks paths reused in the multi-clause ABI fixture.
    """

    benchmark_id: str
    category: str
    description: str
    workspace_root: str
    aux_roots: tuple[str, ...]
    selectors: tuple[str, ...]
    depth_tier: int
    feature_tags: tuple[str, ...]
    rule_kinds: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        if not self.benchmark_id or not self.selectors or self.depth_tier < 0:
            raise ValueError("expected an ID, selectors and a nonnegative depth tier")
        if self.rule_kinds and (
            len(self.rule_kinds) != len(self.selectors) or set(self.rule_kinds) - _RULES
        ):
            raise ValueError("expected one valid rule kind per selector")
        for root in (self.workspace_root, *self.aux_roots):
            as_path(root)
        for text in self.selectors:
            parse_selector(text)

    def to_dict(self) -> dict:
        data = asdict(self)
        for key in ("aux_roots", "selectors", "feature_tags", "rule_kinds"):
            data[key] = list(data[key])
        return data

    @classmethod
    def from_dict(cls, data: dict) -> BenchmarkPolicy:
        fields = dict(data)
        for key in ("aux_roots", "selectors", "feature_tags", "rule_kinds"):
            values = fields.get(key, [])
            if not isinstance(values, (list, tuple)) or not all(isinstance(x, str) for x in values):
                raise ValueError(f"expected an array of strings for {key}")
            fields[key] = tuple(values)
        return cls(**fields)


def _policy(
    identifier: str, category: str, description: str, *rules: tuple[str, str],
    aux: tuple[str, ...] = (), tags: tuple[str, ...] = (),
) -> BenchmarkPolicy:
    kinds, texts = zip(*rules)
    selectors = tuple(map(parse_selector, texts))
    features = set(tags)
    if aux:
        features.add("multi_root")
    for selector in selectors:
        if isinstance(selector, Glob):
            if "**" in selector.segments:
                features.add("globstar")
            if any("{" in s for s in selector.segments):
                features.add("brace")
            if any(s != "**" and ("*" in s or "?" in s) for s in selector.segments):
                features.add("wildcard")
        else:
            features.add("literal" if isinstance(selector, Literal) else "subpath")
    root = "/work"
    return BenchmarkPolicy(
        identifier, category, description, root, aux, texts,
        pattern_depth(selectors, (root, *aux)), tuple(sorted(features)), kinds,
    )


def build_benchmark_corpus() -> tuple[BenchmarkPolicy, ...]:
    """Return the fixed 4/5/4/4/4/4 design in paper order."""
    return (
        _policy("manifest", BASELINE, "Read one build manifest.",
                ("ReadAllow", "Literal(/work/build.toml)"), tags=("landlock_abi",)),
        _policy("source-tree", BASELINE, "Read the entire source tree.",
                ("ReadAllow", "Subpath(/work/src)")),
        _policy("build-output", BASELINE, "Read a lockfile and write a build directory.",
                ("ReadAllow", "Literal(/work/packages.lock)"),
                ("WriteAllow", "Subpath(/work/build)")),
        _policy("scratch", BASELINE, "Read inputs and write a separate scratch tree.",
                ("ReadAllow", "Subpath(/work/input)"),
                ("WriteAllow", "Subpath(/scratch)"), aux=("/scratch",), tags=("landlock_abi",)),
        _policy("python", RECURSIVE, "Collect Python files at arbitrary depth.",
                ("ReadAllow", "Glob(/work/**/*.py)")),
        _policy("assets", RECURSIVE, "Index every nested asset tree.",
                ("ReadAllow", "Glob(/work/**/assets/**)")),
        _policy("package-tests", RECURSIVE, "Match package tests and their nested data.",
                ("ReadAllow", "Glob(/work/packages/**/tests/**/test_*.py)"),
                ("ReadAllow", "Glob(/work/packages/**/tests/**/data/**)")),
        _policy("documentation", RECURSIVE, "Build manuals from nested pages and images.",
                ("ReadAllow", "Glob(/work/**/docs/**/*.md)"),
                ("ReadAllow", "Glob(/work/**/docs/**/*.png)"),
                ("WriteAllow", "Glob(/work/site/**)")),
        _policy("modules", RECURSIVE, "Compile nested modules with separate generated trees.",
                ("ReadAllow", "Glob(/work/**/src/**/*.c)"),
                ("ReadAllow", "Glob(/work/**/include/**/*.h)"),
                ("WriteAllow", "Glob(/work/**/build/**/obj/**)"),
                ("WriteAllow", "Glob(/work/**/build/**/log/**)")),
        _policy("reports", CHOICE, "Read single-letter draft or final reports.",
                ("ReadAllow", "Glob(/work/reports/{draft,final}/?.txt)")),
        _policy("frontend", CHOICE, "Read component sources with alternative extensions.",
                ("ReadAllow", "Glob(/work/ui/*.{js,ts,tsx})")),
        _policy("locales", CHOICE, "Bundle two-letter locales and alternative formats.",
                ("ReadAllow", "Glob(/work/{app,lib}/locales/??/*.{json,yml})"),
                ("WriteAllow", "Glob(/work/dist/??.json)")),
        _policy("variants", CHOICE, "Select nested build variants and numbered maps.",
                ("ReadAllow", "Glob(/work/{debug,{release,profile}}/lib*.a)"),
                ("ReadAllow", "Glob(/work/maps/map-??.{txt,csv})")),
        _policy("read-exception", OVERLAP, "Restore one readable file in an excluded tree.",
                ("ReadDeny", "Subpath(/work/drafts)"),
                ("ReadAllow", "Literal(/work/drafts/index.md)"), tags=("overlap",)),
        _policy("write-exclusion", OVERLAP, "Exclude the index from a writable cache.",
                ("WriteAllow", "Subpath(/work/cache)"),
                ("WriteDeny", "Literal(/work/cache/index)"), tags=("overlap",)),
        _policy("generated", OVERLAP, "Exclude generated files under writable source trees.",
                ("WriteAllow", "Glob(/work/**/src/**)"),
                ("WriteDeny", "Glob(/work/**/src/**/generated/**)"), tags=("overlap",)),
        _policy("templates", OVERLAP, "Read template examples while keeping templates fixed.",
                ("ReadDeny", "Subpath(/work/templates)"),
                ("ReadAllow", "Glob(/work/templates/*/example.txt)"),
                ("WriteAllow", "Subpath(/work)"),
                ("WriteDeny", "Subpath(/work/templates)"), tags=("overlap",)),
        _policy("empty", HIERARCHY, "Start with an empty workspace.",
                ("WriteAllow", "Subpath(/work)"), tags=("empty_dir",)),
        _policy("first-build", HIERARCHY, "Create a missing output tree and its first index.",
                ("WriteAllow", "Literal(/work/out)"),
                ("WriteAllow", "Literal(/work/out/index)"), tags=("nonexistent",)),
        _policy("empty-shard", HIERARCHY, "Populate an empty shard in a nested cache.",
                ("ReadAllow", "Subpath(/work/cache/objects/ab)"),
                ("WriteAllow", "Subpath(/work/cache/objects/ab/cd)"),
                tags=("deep_tree", "empty_dir")),
        _policy("missing-leaf", HIERARCHY, "Create a missing result below a deep run tree.",
                ("WriteAllow", "Literal(/work/build/runs/unit/latest/result.xml)"),
                tags=("deep_tree", "nonexistent")),
        _policy("library", WORKSPACE, "Build a library and retain immutable reference data.",
                ("ReadAllow", "Literal(/work/project.toml)"),
                ("ReadAllow", "Subpath(/work/src)"),
                ("ReadAllow", "Glob(/work/tests/**/*.py)"),
                ("WriteAllow", "Subpath(/work/build)"),
                ("WriteDeny", "Subpath(/work/build/reference)"), tags=("overlap",)),
        _policy("web", WORKSPACE, "Bundle web assets with a separate compiler cache.",
                ("ReadAllow", "Literal(/work/package.json)"),
                ("ReadAllow", "Glob(/work/src/**/*.{ts,tsx})"),
                ("ReadAllow", "Glob(/work/styles/**/*.css)"),
                ("ReadAllow", "Subpath(/work/public)"),
                ("WriteAllow", "Subpath(/work/dist)"),
                ("WriteAllow", "Subpath(/cache/web)"),
                ("WriteDeny", "Literal(/work/dist/manifest.lock)"),
                aux=("/cache/web",), tags=("overlap",)),
        _policy("analysis", WORKSPACE, "Transform partitioned datasets and stage reports.",
                ("ReadAllow", "Literal(/work/pipeline.yml)"),
                ("ReadAllow", "Glob(/work/data/{train,test}/part-??.csv)"),
                ("ReadAllow", "Subpath(/work/models)"),
                ("ReadAllow", "Glob(/work/scripts/**/*.py)"),
                ("ReadAllow", "Subpath(/work/schemas)"),
                ("WriteAllow", "Subpath(/work/reports)"),
                ("WriteAllow", "Subpath(/scratch/jobs)"),
                ("WriteDeny", "Glob(/work/reports/**/published/**)"),
                ("WriteDeny", "Literal(/scratch/jobs/queue)"),
                aux=("/scratch/jobs",), tags=("overlap",)),
        _policy("monorepo", WORKSPACE, "Build packages with shared tools, logs and test outputs.",
                ("ReadAllow", "Literal(/work/packages.lock)"),
                ("ReadAllow", "Subpath(/work/tools)"),
                ("ReadAllow", "Glob(/work/packages/*/src/**/*.{c,h})"),
                ("ReadAllow", "Glob(/work/packages/*/tests/**)"),
                ("ReadAllow", "Glob(/work/config/{debug,release}/*.toml)"),
                ("ReadDeny", "Subpath(/work/packages/archive)"),
                ("WriteAllow", "Glob(/work/packages/*/out/**)"),
                ("WriteAllow", "Subpath(/work/logs)"),
                ("WriteAllow", "Subpath(/cache/objects)"),
                ("WriteAllow", "Subpath(/scratch/tests)"),
                ("WriteDeny", "Glob(/work/logs/**/final-?.txt)"),
                ("WriteDeny", "Literal(/cache/objects/version)"),
                aux=("/cache/objects", "/scratch/tests"), tags=("overlap",)),
    )


def filter_corpus(
    corpus: Iterable[BenchmarkPolicy], *, category: str | None = None, tags: Iterable[str] = (),
) -> tuple[BenchmarkPolicy, ...]:
    """Keep policies matching the category and every requested tag."""
    required = set(tags)
    return tuple(p for p in corpus if (category is None or p.category == category)
                 and required.issubset(p.feature_tags))


def summarize_corpus(corpus: Iterable[BenchmarkPolicy]) -> dict:
    policies = tuple(corpus)
    return {
        "benchmark_count": len(policies),
        "selector_count": sum(len(p.selectors) for p in policies),
        "categories": dict(Counter(p.category for p in policies)),
        "features": dict(Counter(t for p in policies for t in p.feature_tags)),
    }


def corpus_to_json(corpus: Iterable[BenchmarkPolicy]) -> str:
    return json.dumps([p.to_dict() for p in corpus], indent=2, sort_keys=True) + "\n"


def corpus_from_json(payload: str) -> tuple[BenchmarkPolicy, ...]:
    data = json.loads(payload)
    if not isinstance(data, list):
        raise ValueError("expected a JSON array of policies")
    policies = tuple(BenchmarkPolicy.from_dict(item) for item in data)
    if len({p.benchmark_id for p in policies}) != len(policies):
        raise ValueError("duplicate benchmark ID")
    return policies
