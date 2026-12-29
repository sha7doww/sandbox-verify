"""Compile the five saved JSON reports into anonymous paper exhibits."""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

from sandbox_verify.artifact.release_digest import compute_source_tree_digest

from .latex_builder import HygieneError, write_exhibits
from .ledger import load_bundle


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("macos-live", "linux-live", "e2e-report", "scale-report",
                 "hardening-study", "out-dir"):
        parser.add_argument("--" + flag, type=Path, required=True)
    parser.add_argument("--require-certified-live", "--strict", action="store_true",
                        help="Require an AUD-05 live observation receipt for every case.")
    parser.add_argument("--require-all-steps-ok", action="store_true",
                        help="Require every step to succeed under enforcement.")
    parser.add_argument("--linux-release",
                        help="Optional numeric release supplied by the experiment description.")
    parser.add_argument("--source-root", type=Path,
                        help="Bind the content-addressed digest of this allowlisted source "
                             "tree. Only the aggregate digest, the file count and tool "
                             "versions are published; no location is recorded.")
    args = parser.parse_args(argv)
    try:
        binding = (None if args.source_root is None
                   else compute_source_tree_digest(args.source_root).summary())
        data = load_bundle(args.macos_live, args.linux_live, args.e2e_report,
                           args.scale_report, args.hardening_study,
                           linux_release=args.linux_release, source_tree_digest=binding)
        total = len(data.oracle)
        observations = data.certified_observation_count
        positives = data.certified_positive_count
        summary = (f"AUD-05 certified {observations}/{total} live observations "
                   f"({positives} all OK, {data.certified_denial_count} with denials, "
                   f"{data.certified_omitted_fail_open_count} with a documented omission), "
                   f"{data.startup_blocked_count} startup blocks, "
                   f"{data.flipped_count}/{len(data.pairs)} changed pairs, "
                   f"{data.step_flip_count} step transitions")
        if binding is not None:
            summary += (f", source tree {data.source_tree_short} "
                        f"over {data.source_tree_file_count} files")
        if ((args.require_certified_live and (observations != total or data.startup_blocked_count))
                or (args.require_all_steps_ok and positives != total)):
            print(f"{summary}. Strict mode withheld the exhibits.", file=sys.stderr)
            return 1
        write_exhibits(data, args.out_dir)
    except HygieneError as exc:
        print(exc, file=sys.stderr)
        return 1
    except (ValueError, KeyError, TypeError, AttributeError, OverflowError, OSError) as exc:
        # Never echo input paths, arbitrary labels, or untrusted diagnostics.
        print(f"Exhibit generation failed ({type(exc).__name__}).", file=sys.stderr)
        return 1
    print(f"{summary}. Hygiene scan passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
