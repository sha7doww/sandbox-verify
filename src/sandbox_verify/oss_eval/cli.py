"""Evaluate a pinned OSS corpus with all 4 real compilers or replay exports offline."""

from __future__ import annotations

import argparse
from dataclasses import fields
import json
from pathlib import Path

from .runner import build_oss_live_bundles, evaluate_corpus
from .scanner import EnvFile, OssRepoProfile, load_manifest, scan_repo
from .tables import export_report


def _replay_profiles(report: dict):
    for row in report["repos"]:
        if row["slug"] in report["topologies"]:
            data = {**row, **report["topologies"][row["slug"]]}
            data["env_files"] = tuple(EnvFile(**item) for item in data["env_files"])
            data["config_sinks"] = tuple(data["config_sinks"])
            data["empty_protected_dirs"] = tuple(data["empty_protected_dirs"])
            data["benign_source_files"] = tuple(data["benign_source_files"])
            data["files"] = tuple(data["files"])
            data["directories"] = tuple(data["directories"])
            yield OssRepoProfile(**{f.name: data[f.name] for f in fields(OssRepoProfile)})


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--manifest", type=Path)
    source.add_argument("--from-json", type=Path)
    parser.add_argument("--targets-root", type=Path)
    parser.add_argument("--compiler-targets-root", type=Path, default=None)
    parser.add_argument("--out-dir", type=Path, required=True)
    parser.add_argument("--emit-bundles", action="store_true")
    args = parser.parse_args(argv)

    if args.from_json:
        report = json.loads(args.from_json.read_text(encoding="utf-8"))
        if report.get("schema_version") != 2:
            parser.error("Unknown OSS evaluation schema")
    else:
        if args.targets_root is None:
            parser.error("--manifest requires --targets-root")
        entries = load_manifest(args.manifest)
        profiles = [scan_repo(entry, args.targets_root) for entry in entries]
        if any(
            args.out_dir.resolve().is_relative_to((args.targets_root / e["path"]).resolve())
            for e in entries
        ):
            parser.error("Output directory overlaps a checkout")
        report = evaluate_corpus(profiles, targets_root=args.compiler_targets_root)

    bundles = None
    if args.emit_bundles:
        bundles = build_oss_live_bundles(
            _replay_profiles(report),
            targets_root=args.compiler_targets_root,
        )
        counts = {"macos": len(bundles[0]), "linux": len(bundles[1])}
        if "dry_run" in report and report["dry_run"] != counts:
            parser.error("Bundle counts disagree with the report")
        report["dry_run"] = counts

    export_report(report, args.out_dir, bundles)
    s = report["summary"]
    print(
        f'{s["repo_count"]} repositories, {s["total_files"]} files, '
        f'{s["real_upstream_agents"]}/4 real compilers ({s["compiler_backend_pairs"]} pairs), '
        f'{s["lowering_probes"]} lowering probes, {s["lowering_mismatches"]} mismatches'
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
