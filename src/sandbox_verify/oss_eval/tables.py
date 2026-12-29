"""Canonical exports of real-compiler OSS evaluations for replication and typesetting."""

from __future__ import annotations

import csv
import io
import json
from pathlib import Path

from ..artifact.exporter import HygieneScanner
from .runner import COMPILER_BACKENDS

_COMPILER_LABELS = {
    "sandbox-runtime/sbpl": "sandbox-runtime / SBPL",
    "sandbox-runtime/bwrap": "sandbox-runtime / bwrap",
    "gemini-cli/sbpl": "gemini-cli / SBPL",
    "gemini-cli/bwrap": "gemini-cli / bwrap",
    "codex/sbpl": "codex / SBPL",
    "codex/bwrap": "codex / bwrap",
    "openshell/landlock": "openshell / Landlock",
}


def _json(data) -> str:
    return json.dumps(data, sort_keys=True, ensure_ascii=False, allow_nan=False, indent=2) + "\n"


def _csv(rows) -> str:
    fieldnames = list(dict.fromkeys(k for row in rows for k in row))
    stream = io.StringIO(newline="")
    writer = csv.DictWriter(stream, fieldnames=fieldnames, restval="", lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return stream.getvalue()


def _repo_row(repo: dict) -> dict:
    comp = repo["complexity"]
    return {
        **{
            k: repo[k]
            for k in (
                "slug",
                "repo",
                "category",
                "commit",
                "file_count",
                "dir_count",
                "max_depth",
                "symlink_count",
                "dangling_symlink_count",
            )
        },
        "env_count": len(repo["env_files"]),
        "deep_env_count": repo["deep_env_count"],
        "standard_protected_count": repo["standard_protected_count"],
        **{
            k: len(repo[k])
            for k in (
                "config_sinks",
                "empty_protected_dirs",
                "benign_source_files",
                "missing_targets",
            )
        },
        "d_sel": comp["d_sel"],
        "residual_states": comp["residual_states"],
        "depth_bound": comp["depth_bound"],
    }


def _hardening_row(row: dict) -> dict:
    out: dict = {}
    for key in sorted(row):
        val = row[key]
        if isinstance(val, dict):
            for subkey, subval in sorted(val.items()):
                out[key + "_" + subkey] = "|".join(subval) if isinstance(subval, list) else subval
        elif isinstance(val, list):
            out[key] = "|".join(str(x) for x in val)
        else:
            out[key] = val
    return {k: out[k] for k in dict.fromkeys(["slug", "agent", "backend", "compiler_backend", *out])}


def _rate(ratio: float | None) -> str:
    return "--" if ratio is None else f"{100 * ratio:.1f}%"


def _ratio_cell(num: int, den: int) -> str:
    if not den:
        return "--"
    return f"{num}/{den} ({100 * num / den:.1f}%)"


def _before_after_cell(before: int, after: int, total: int) -> str:
    if not total:
        return "--"
    return f"{before}->{after}/{total}"


def _macros(s: dict) -> dict:
    comp = s["complexity"]
    ll = s["landlock_theorem_7_24"]
    part = ll["theorem_7_24_partition"]
    return {
        "OssRepoCount": s["repo_count"],
        "OssTotalFiles": f'{s["total_files"]:,}',
        "OssTotalSymlinks": s["total_symlinks"],
        "OssMaxDepth": s["max_depth"],
        "OssReposWithEnv": s["repos_with_env"],
        "OssEnvCount": s["env_count"],
        "OssReposWithDeepEnv": s["repos_with_deep_env"],
        "OssDeepEnvCount": s["deep_env_count"],
        "OssDeepEnvShare": _rate(s["deep_env_share"]),
        "OssStdProtectedCount": s["std_protected_count"],
        "OssBenignSourceCount": s["benign_source_count"],
        "OssDSelMin": comp["d_sel"]["min"],
        "OssDSelMedian": comp["d_sel"]["p50"],
        "OssDSelMax": comp["d_sel"]["max"],
        "OssResidualMin": comp["residual_states"]["min"],
        "OssResidualMedian": comp["residual_states"]["p50"],
        "OssResidualMax": comp["residual_states"]["max"],
        "OssRealUpstreamAgents": s["real_upstream_agents"],
        "OssCompilerPairs": s["compiler_backend_pairs"],
        "OssLoweringComplete": s["lowering_status"].get("COMPLETE", 0),
        "OssLoweringProbes": f'{s["lowering_probes"]:,}',
        "OssLoweringMismatches": s["lowering_mismatches"],
        "OssLandlockZeroGrowthLost": _rate(ll["single_root_zero_growth"]["benign_write_lost_rate"]),
        "OssLandlockTopSplitSaved": _rate(ll["top_level_dir_split"]["benign_write_saved_rate"]),
        "OssLandlockMaxSplitSaved": _rate(
            ll["maximal_clean_subtree_split"]["benign_write_saved_rate"]
        ),
        "OssLandlockIrreducibleLost": _rate(part["irreducible_directory_rule_loss_rate"]),
        "OssLandlockImmediateSiblingLost": _rate(
            part["irreducible_immediate_parent_sibling_rate"]
        ),
    }


def _tables(report: dict):
    s = report["summary"]
    comp = s["complexity"]
    cb_map = s["compiler_backends"]

    # Table 1: Compact 7-row real upstream compiler x backend summary
    compiler_rows = []
    for agent, backend in COMPILER_BACKENDS:
        key = f"{agent}/{backend}"
        m = cb_map[key]
        complete = m["lowering_status"].get("COMPLETE", 0)
        total_lowered = 2 * m["pairs"]
        ben_rw = f'{_rate(m["benign_read"]["preservation_rate"])} / {_rate(m["benign_write"]["preservation_rate"])}'
        compiler_rows.append(
            (
                _COMPILER_LABELS[key],
                m["projected_out_rules"],
                f'{m["rules_before"]}->{m["rules_after"]}',
                _before_after_cell(
                    m["env_write"]["blocked_before"],
                    m["env_write"]["blocked_after"],
                    m["env_write"]["total"],
                ),
                _before_after_cell(
                    m["std_protected_write"]["blocked_before"],
                    m["std_protected_write"]["blocked_after"],
                    m["std_protected_write"]["total"],
                ),
                ben_rw,
                f'{complete}/{total_lowered} ({m["lowering_mismatches"]})',
            )
        )

    gem_bw = cb_map["gemini-cli/bwrap"]
    srt_sb = cb_map["sandbox-runtime/sbpl"]
    gem_sb = cb_map["gemini-cli/sbpl"]
    gem_unmasked = gem_bw.get("env_unmasked_before", 0)
    srt_fcntl_miss = srt_sb["pairs"] - srt_sb.get("sbpl_dynamic", {}).get(
        "fcntl_80_110_blocked_before", 0
    )
    gem_fcntl_miss = gem_sb["pairs"] - gem_sb.get("sbpl_dynamic", {}).get(
        "fcntl_80_110_blocked_before", 0
    )
    srt_unlink_exp = srt_sb.get("sbpl_dynamic", {}).get("nested_env_dir_unlink_exposed_before", 0)
    srt_unlink_tot = srt_sb.get("sbpl_dynamic", {}).get("nested_env_dirs_total", 0)

    yield (
        "compilers",
        f'Real unmodified upstream compiler evaluation across {s["repo_count"]} pinned OSS '
        f'repositories ({s["total_files"]:,} regular files, {s["total_symlinks"]} symlinks, '
        f'max depth {s["max_depth"]}; {s["env_count"]} .env* files with '
        f'{s["deep_env_count"]}/{s["env_count"]} ({_rate(s["deep_env_share"])}) at depth >= 4 '
        f'across {s["repos_with_deep_env"]} repos; selector depth D in '
        f'[{comp["d_sel"]["min"]}, {comp["d_sel"]["max"]}] med {comp["d_sel"]["p50"]}, '
        f'Myhill-Nerode states R in [{comp["residual_states"]["min"]}, '
        f'{comp["residual_states"]["max"]}] med {comp["residual_states"]["p50"]}). '
        f'Proj. counts projected-out non-FS rules/mounts ({s["dropped_filesystem_rules_total"]} '
        f'dropped FS rules). .env W and Std W show writes blocked before->after hardening over '
        f'{s["env_count"]} .env* and {s["std_protected_count"]} standard-protected files; '
        f'Benign R/W shows preserved read/write rates over {s["benign_source_count"]} sampled '
        f'source files; Val. (Diff) reports COMPLETE AST->IR lowerings and probe mismatches '
        f'({s["lowering_probes"]:,} total probes, {s["lowering_mismatches"]} mismatches). '
        f'Dynamic gaps closed: gemini-cli/bwrap left {gem_unmasked}/{s["env_count"]} deep .env* '
        f'unmasked (GEM-3) and the remainder writable (GEM-4); sandbox-runtime/SBPL left '
        f'{srt_unlink_exp}/{srt_unlink_tot} nested .env ancestor dirs unpinned (SRT-1/2) and '
        f'omitted fcntl 80/110 on {srt_fcntl_miss}/{s["repo_count"]} repos (gemini-cli/SBPL: '
        f'{gem_fcntl_miss}/{s["repo_count"]}); all {s["idempotent_total"]}/{s["compiler_backend_pairs"]} '
        f'hardened pairs are idempotent and round-trip.',
        (
            "Compiler / Backend",
            "Proj.",
            "Rules (B->A)",
            ".env W (B->A)",
            "Std W (B->A)",
            "Benign R/W",
            "Val. (Diff)",
        ),
        compiler_rows,
    )

    # Table 2: Compact 3-row Landlock Theorem 7.24 collateral-cost decomposition
    ll = s["landlock_theorem_7_24"]
    part = ll["theorem_7_24_partition"]
    ll_rows = []
    for label, key in (
        ("Single-root zero-growth (H-LL-2 on /ws)", "single_root_zero_growth"),
        ("Top-level clean-dir split", "top_level_dir_split"),
        ("Maximal clean-subtree split (Thm. 7.24 bound)", "maximal_clean_subtree_split"),
    ):
        m = ll[key]
        ll_rows.append(
            (
                label,
                f'+{m["extra_rw_dir_rules"]}' if m["extra_rw_dir_rules"] else "0",
                _ratio_cell(m["std_write_blocked"], m["std_write_total"]),
                _ratio_cell(m["missing_create_blocked"], m["missing_create_total"]),
                _rate(m["benign_read_rate"]),
                _ratio_cell(m["benign_write_saved"], m["benign_total"]),
                _ratio_cell(m["benign_write_lost"], m["benign_total"]),
            )
        )

    yield (
        "landlock-thm724",
        f'Landlock Theorem 7.24 collateral-cost decomposition on real openshell ABI v3 policies '
        f'across {s["repo_count"]} OSS repositories ({part["benign_total"]} sampled benign source '
        f'files). Single-root zero-growth tightening (H-LL-2 on /ws) trades all benign writes '
        f'for 0 extra rules; splitting clean source subtrees recovers '
        f'{part["recoverable_disjoint_subtree_writes"]}/{part["benign_total"]} '
        f'({_rate(part["recoverable_disjoint_subtree_rate"])}) benign writes while keeping 100% '
        f'protected-write and missing-create blocking, isolating an irreducible directory-rule '
        f'lower bound of {part["irreducible_directory_rule_loss"]}/{part["benign_total"]} '
        f'({_rate(part["irreducible_directory_rule_loss_rate"])}): '
        f'{part["irreducible_immediate_parent_sibling_loss"]}/{part["benign_total"]} '
        f'({_rate(part["irreducible_immediate_parent_sibling_rate"])}) share an immediate parent '
        f'directory directly with a protected or missing leaf (e.g., /ws with .env/.mcp.json) '
        f'and {part["ancestor_of_deep_protected_loss"]}/{part["benign_total"]} '
        f'({_rate(part["ancestor_of_deep_protected_rate"])}) reside directly inside an ancestor '
        f'directory of a deeper protected leaf.',
        (
            "Landlock Strategy",
            "Extra Rules",
            "Std W Blk.",
            "Create Blk.",
            "Benign R",
            "Writes Saved",
            "Writes Lost",
        ),
        ll_rows,
    )


_TEX = str.maketrans(
    {
        **{c: "\\" + c for c in "&%$#_{}"},
        "\\": r"\textbackslash{}",
        "^": r"\textasciicircum{}",
        "~": r"\textasciitilde{}",
    }
)


def _tex(value) -> str:
    return ("--" if value is None else str(value)).translate(_TEX)


def render_tex(report: dict) -> str:
    lines = [
        "\\newcommand{\\" + name + "}{" + _tex(value) + "}"
        for name, value in _macros(report["summary"]).items()
    ]
    for key, caption, headers, rows in _tables(report):
        lines.extend(
            [
                "",
                r"\begin{table}[t]",
                r"\centering",
                r"\caption{" + _tex(caption) + "}",
                r"\label{tab:oss-" + key + "}",
                r"\ifdefined\Description",
                r"\Description{" + _tex(caption) + "}",
                r"\fi",
                r"\footnotesize",
                r"\setlength{\tabcolsep}{3pt}",
                r"\begin{tabular}{@{}l" + "r" * (len(headers) - 1) + "@{}}",
                r"\toprule",
                " & ".join(map(_tex, headers)) + r" \\",
                r"\midrule",
                *(" & ".join(map(_tex, row)) + r" \\" for row in rows),
                r"\bottomrule",
                r"\end{tabular}",
                r"\end{table}",
            ]
        )
    return "\n".join(lines) + "\n"


def render_markdown(report: dict) -> str:
    s = report["summary"]
    comp = s["complexity"]
    lines = [
        "# Real-compiler OSS policy evaluation",
        "",
        f'Evaluated all {s["real_upstream_agents"]}/4 unmodified upstream compilers '
        f'(all_real_upstream={s["all_real_upstream"]}, fallback_agents={s["fallback_agents"]}) '
        f'across {s["repo_count"]} pinned OSS checkouts ({s["total_files"]:,} regular files, '
        f'{s["total_symlinks"]} symlinks, max depth {s["max_depth"]}). '
        f'Of {s["repo_count"]} checkouts, {s["repos_with_env"]} contain {s["env_count"]} .env* '
        f'files, of which {s["deep_env_count"]}/{s["env_count"]} ({_rate(s["deep_env_share"])}) '
        f'lie at depth >= 4 across {s["repos_with_deep_env"]} checkouts. '
        f'Policy complexity: selector depth D in [{comp["d_sel"]["min"]}, {comp["d_sel"]["max"]}] '
        f'(median {comp["d_sel"]["p50"]}), Myhill-Nerode residual states R in '
        f'[{comp["residual_states"]["min"]}, {comp["residual_states"]["max"]}] '
        f'(median {comp["residual_states"]["p50"]}).',
        "",
        *["- " + report["scope"][k] for k in sorted(report["scope"])],
    ]

    def row(items):
        cells = ["--" if v is None else str(v).replace("|", r"\|") for v in items]
        return "| " + " | ".join(cells) + " |"

    for key, caption, headers, rows in _tables(report):
        lines.extend(
            [
                "",
                "## " + key.replace("-", " ").capitalize(),
                "",
                caption,
                "",
                row(headers),
                row(["---", *(["---:"] * (len(headers) - 1))]),
                *map(row, rows),
            ]
        )
    return "\n".join(lines) + "\n"


def export_report(report: dict, out_dir: Path | str, bundles=None) -> None:
    documents = {
        "oss-eval-report.json": _json(report),
        "oss-repos.csv": _csv([_repo_row(r) for r in report["repos"]]),
        "oss-hardening.csv": _csv([_hardening_row(r) for r in report["hardening"]]),
        "oss-tables.md": render_markdown(report),
        "oss-tables.tex": render_tex(report),
    }
    if bundles is not None:
        for suite, platform_name, cases in (
            ("macos", "Darwin", bundles[0]),
            ("linux", "Linux", bundles[1]),
        ):
            documents[f"oss-{suite}-bundle.json"] = _json(
                {
                    "schema_version": 1,
                    "suite": suite,
                    "target_platform": platform_name,
                    "case_count": len(cases),
                    "cases": [c.to_dict() for c in cases],
                }
            )
    out = Path(out_dir)
    scanner = HygieneScanner()
    for name, text in documents.items():
        if scanner.scan_file(name, text.encode("utf-8")):
            raise ValueError(f"Anonymous export rejected for {name}")
        if (out / name).is_symlink():
            raise ValueError("Refusing symlink output")
    out.mkdir(parents=True, exist_ok=True)
    for name, text in documents.items():
        (out / name).write_bytes(text.encode("utf-8"))
