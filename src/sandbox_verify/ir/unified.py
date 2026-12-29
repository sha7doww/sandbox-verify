"""Backend-agnostic wrapper IR with lossless JSON round-tripping.

:class:`UnifiedSandboxIR` is the hand-off point between the *extractor* side of
the pipeline (which parses a real agent's emitted SBPL text, ``bwrap`` argv, or
Landlock ruleset construction) and the *verifier* side in
:mod:`sandbox_verify.verifier`.  Extractors only need to produce the JSON shape
that :meth:`UnifiedSandboxIR.from_dict` accepts; no verifier internals leak out.
"""

from __future__ import annotations

import json
from dataclasses import dataclass, field

from .bwrap import BwrapProfile
from .landlock import LandlockProfile
from .policy import LoweringHints, PolicySpec
from .sbpl import SBPLProfile

__all__ = ["Backend", "UnifiedSandboxIR"]


class Backend:
    SBPL = "sbpl"
    BWRAP = "bwrap"
    LANDLOCK = "landlock"


@dataclass
class UnifiedSandboxIR:
    """One lowered sandbox profile, tagged with the backend that produced it."""

    name: str
    backend: str
    sbpl: SBPLProfile | None = None
    bwrap: BwrapProfile | None = None
    landlock: LandlockProfile | None = None
    policy: PolicySpec | None = None
    hints: LoweringHints = field(default_factory=LoweringHints)
    metadata: dict = field(default_factory=dict)

    def __post_init__(self) -> None:
        if self.backend not in (Backend.SBPL, Backend.BWRAP, Backend.LANDLOCK):
            raise ValueError(f"unknown backend {self.backend!r}")
        if self.profile is None:
            raise ValueError(f"IR {self.name!r} declares backend {self.backend!r} but has no profile")

    @property
    def profile(self) -> SBPLProfile | BwrapProfile | LandlockProfile | None:
        return {
            Backend.SBPL: self.sbpl,
            Backend.BWRAP: self.bwrap,
            Backend.LANDLOCK: self.landlock,
        }[self.backend]

    # -- serialisation -----------------------------------------------------
    def to_dict(self) -> dict:
        out: dict = {
            "name": self.name,
            "backend": self.backend,
            "hints": self.hints.to_dict(),
            "metadata": dict(self.metadata),
        }
        if self.sbpl is not None:
            out["sbpl"] = self.sbpl.to_dict()
        if self.bwrap is not None:
            out["bwrap"] = self.bwrap.to_dict()
        if self.landlock is not None:
            out["landlock"] = self.landlock.to_dict()
        if self.policy is not None:
            out["policy"] = self.policy.to_dict()
        return out

    @classmethod
    def from_dict(cls, data: dict) -> "UnifiedSandboxIR":
        return cls(
            name=data["name"],
            backend=data["backend"],
            sbpl=SBPLProfile.from_dict(data["sbpl"]) if data.get("sbpl") else None,
            bwrap=BwrapProfile.from_dict(data["bwrap"]) if data.get("bwrap") else None,
            landlock=(
                LandlockProfile.from_dict(data["landlock"]) if data.get("landlock") else None
            ),
            policy=PolicySpec.from_dict(data["policy"]) if data.get("policy") else None,
            hints=LoweringHints.from_dict(data.get("hints", {})),
            metadata=dict(data.get("metadata", {})),
        )

    def to_json(self, *, indent: int = 2) -> str:
        return json.dumps(self.to_dict(), indent=indent, sort_keys=True)

    @classmethod
    def from_json(cls, text: str) -> "UnifiedSandboxIR":
        return cls.from_dict(json.loads(text))

    # -- convenience --------------------------------------------------------
    def describe(self) -> str:
        if self.backend == Backend.SBPL:
            assert self.sbpl is not None
            return f"{self.name} [sbpl, {len(self.sbpl.rules)} rules]"
        if self.backend == Backend.BWRAP:
            assert self.bwrap is not None
            return f"{self.name} [bwrap, {len(self.bwrap.mounts)} mounts]"
        assert self.landlock is not None
        return (
            f"{self.name} [landlock abi{self.landlock.abi_version}, "
            f"{len(self.landlock.rules)} rules]"
        )
