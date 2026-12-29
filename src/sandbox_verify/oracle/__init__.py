"""POSIX fixture materialization, offline previews, and local conformance checks."""

from .materializer import MaterializedCase, materialize_case, snapshot_tree
from .runner import report_json, run_batch, run_oracle_case
from .schema import (
    BackendExecSpec, InitialEntry, OracleCase, OracleResult, StepOutcome, TraceStep,
)

__all__ = [
    "BackendExecSpec", "InitialEntry", "MaterializedCase", "OracleCase", "OracleResult",
    "StepOutcome", "TraceStep", "materialize_case", "report_json", "run_batch",
    "run_oracle_case", "snapshot_tree",
]
