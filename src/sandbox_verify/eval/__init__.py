"""Synthetic, in-memory evaluation of selector languages and policy ASTs."""

from collections.abc import Callable
from statistics import median
from time import perf_counter_ns
from typing import TypeVar

_T = TypeVar("_T")
TIMING_SAMPLES = 5


def _measure(operation: Callable[[], _T]) -> tuple[_T, float]:
    """Return the last result and median elapsed milliseconds after one warmup."""
    result = operation()
    samples = []
    for _ in range(TIMING_SAMPLES):
        # Release the previous AST or automaton outside the timed interval.
        del result
        start = perf_counter_ns()
        result = operation()
        samples.append(perf_counter_ns() - start)
    return result, median(samples) / 1_000_000
