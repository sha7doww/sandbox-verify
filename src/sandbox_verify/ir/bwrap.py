"""Typed IR for Linux ``bubblewrap`` profiles (the *VFS mount overlay* backend).

A ``bwrap`` command line is an **ordered sequence of mount operations** applied to
a fresh mount namespace.  Unlike a rule list, a mount sequence has no notion of
"deny": confinement is achieved by (a) what is mounted at all and (b) whether the
mount carries ``MS_RDONLY``.  Two structural consequences drive most lowering
bugs in real agents:

* **Shadowing.**  Mounting at ``/ws/cache`` *after* mounting at
  ``/ws/cache/credentials.json`` hides the inner mount -- the protective
  ``--ro-bind`` silently disappears from the namespace.  A compiler that sorts
  its mounts (by destination length, say) reorders protection with respect to
  permission.
* **Setup-time existence.**  ``--ro-bind`` fails outright and ``--ro-bind-try``
  is silently skipped when the *source* does not exist at setup time.  A denied
  path that does not yet exist therefore gets no mount at all and inherits the
  permission of whatever writable mount covers its parent.

:class:`BwrapProfile.effective_vfs` replays the sequence exactly as the kernel
does, so the verifier never has to guess which mount governs a path.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Iterable

from .policy import is_under, normalize_path, path_depth, path_parent

__all__ = [
    "MountKind",
    "WRITABLE_MOUNT_KINDS",
    "READONLY_MOUNT_KINDS",
    "BwrapMount",
    "BwrapProfile",
    "BwrapAccess",
]


class MountKind:
    RO_BIND = "ro-bind"
    BIND = "bind"
    DEV_BIND = "dev-bind"
    RO_BIND_TRY = "ro-bind-try"
    BIND_TRY = "bind-try"
    TMPFS = "tmpfs"
    REMOUNT_RO = "remount-ro"
    SYMLINK = "symlink"
    DEV = "dev"
    DIR = "dir"


#: Mount kinds that leave the destination writable inside the namespace.
WRITABLE_MOUNT_KINDS = frozenset(
    {MountKind.BIND, MountKind.BIND_TRY, MountKind.DEV_BIND, MountKind.TMPFS,
     MountKind.DEV, MountKind.DIR}
)
#: Mount kinds that leave the destination read-only inside the namespace.
READONLY_MOUNT_KINDS = frozenset(
    {MountKind.RO_BIND, MountKind.RO_BIND_TRY, MountKind.REMOUNT_RO, MountKind.SYMLINK}
)
#: ``*-try`` variants are skipped (rather than fatal) when the source is absent.
TRY_MOUNT_KINDS = frozenset({MountKind.RO_BIND_TRY, MountKind.BIND_TRY})
#: Mount kinds that do not need a source path on the host.
SOURCELESS_MOUNT_KINDS = frozenset(
    {MountKind.TMPFS, MountKind.DEV, MountKind.DIR, MountKind.SYMLINK}
)


class BwrapAccess:
    """Access classes a mount overlay can decide."""

    READ = "read"
    WRITE = "write"
    CREATE = "create"
    UNLINK = "unlink"


@dataclass(frozen=True)
class BwrapMount:
    """One element of the mount sequence.

    Attributes
    ----------
    kind
        One of :class:`MountKind`.
    dest
        Destination path inside the new namespace (the part that matters for
        confinement).
    source
        Host-side source path; ``None`` for ``tmpfs``/``dir``/``dev``.
    source_exists_at_setup
        Setup-time existence metadata.  ``False`` makes a ``*-try`` mount vanish
        and a non-``try`` bind fatal.
    symlink_target
        Target for ``--symlink``.
    remount_ro
        A later ``--remount-ro`` applied to this destination.
    origin
        Free-form provenance string ("deny:/ws/x", "widen:missing-allow", ...)
        used when explaining a witness.
    """

    kind: str
    dest: str
    source: str | None = None
    source_exists_at_setup: bool = True
    symlink_target: str | None = None
    origin: str = ""

    @property
    def writable(self) -> bool:
        return self.kind in WRITABLE_MOUNT_KINDS

    @property
    def skipped_at_setup(self) -> bool:
        """``True`` when the kernel never installs this mount."""
        if self.kind in SOURCELESS_MOUNT_KINDS:
            return False
        return not self.source_exists_at_setup and self.kind in TRY_MOUNT_KINDS

    @property
    def fatal_at_setup(self) -> bool:
        """A non-``try`` bind whose source is missing aborts ``bwrap`` entirely."""
        if self.kind in SOURCELESS_MOUNT_KINDS or self.kind in TRY_MOUNT_KINDS:
            return False
        return not self.source_exists_at_setup

    def to_dict(self) -> dict:
        return {
            "kind": self.kind,
            "dest": self.dest,
            "source": self.source,
            "source_exists_at_setup": self.source_exists_at_setup,
            "symlink_target": self.symlink_target,
            "origin": self.origin,
        }

    @classmethod
    def from_dict(cls, data: dict) -> "BwrapMount":
        return cls(
            kind=data["kind"],
            dest=data["dest"],
            source=data.get("source"),
            source_exists_at_setup=bool(data.get("source_exists_at_setup", True)),
            symlink_target=data.get("symlink_target"),
            origin=data.get("origin", ""),
        )

    def to_argv(self) -> list[str]:
        flag = f"--{self.kind}"
        if self.kind in {MountKind.TMPFS, MountKind.DEV, MountKind.DIR}:
            return [flag, self.dest]
        if self.kind == MountKind.SYMLINK:
            return [flag, self.symlink_target or "", self.dest]
        if self.kind == MountKind.REMOUNT_RO:
            return [flag, self.dest]
        return [flag, self.source or self.dest, self.dest]


@dataclass
class BwrapProfile:
    """Ordered mount sequence plus the compiler metadata that produced it."""

    mounts: tuple[BwrapMount, ...] = ()
    #: Directory-traversal depth the compiler used when enumerating protected
    #: paths.  ``None`` means "unbounded".  A finite limit is a soundness bug
    #: whenever the policy pattern is itself unbounded (``**``).
    enumeration_depth_limit: int | None = None
    #: Whether the compiler sorted mounts by destination path length before
    #: emitting them (destroys the deny-after-allow ordering a rule list has).
    sorted_by_destination_length: bool = False
    name: str = "bwrap-profile"
    notes: str = ""

    # -- VFS replay --------------------------------------------------------
    def installed_mounts(self) -> tuple[BwrapMount, ...]:
        """The mounts the kernel actually installs (``*-try`` skips applied)."""
        out = []
        for m in self.mounts:
            if m.fatal_at_setup:
                raise ValueError(
                    f"bwrap would abort: {m.kind} source {m.source!r} missing at setup"
                )
            if m.skipped_at_setup:
                continue
            out.append(m)
        return tuple(out)

    def effective_vfs(self) -> dict[str, BwrapMount]:
        """Replay the sequence: later mounts shadow themselves *and* descendants.

        Mounting at ``d`` covers the dentry ``d``; any mount previously attached
        beneath ``d`` is still attached to the now-hidden subtree and becomes
        unreachable.  The result maps destination -> governing mount.
        """
        table: dict[str, BwrapMount] = {}
        for m in self.installed_mounts():
            dest = normalize_path(m.dest)
            if m.kind == MountKind.REMOUNT_RO:
                # Re-flag an existing mount read-only instead of installing one.
                if dest in table:
                    prev = table[dest]
                    table[dest] = BwrapMount(
                        kind=MountKind.REMOUNT_RO,
                        dest=dest,
                        source=prev.source,
                        source_exists_at_setup=prev.source_exists_at_setup,
                        origin=m.origin or prev.origin,
                    )
                else:
                    table[dest] = m
                continue
            for key in [k for k in table if is_under(k, dest)]:
                del table[key]
            table[dest] = m
        return table

    def governing_mount(self, path: str) -> BwrapMount | None:
        """Longest effective mount destination that is a prefix of *path*."""
        path = normalize_path(path)
        table = self.effective_vfs()
        best: BwrapMount | None = None
        best_len = -1
        for dest, mount in table.items():
            if is_under(path, dest) and path_depth(dest) > best_len:
                best = mount
                best_len = path_depth(dest)
        return best

    def is_mount_destination(self, path: str) -> bool:
        return normalize_path(path) in self.effective_vfs()

    # -- evaluation --------------------------------------------------------
    def explain(self, path: str, access: str) -> tuple[bool, str]:
        path = normalize_path(path)
        if access in (BwrapAccess.CREATE, BwrapAccess.UNLINK):
            if access == BwrapAccess.UNLINK and self.is_mount_destination(path):
                return False, f"EBUSY: {path} is itself a mount destination"
            probe = path_parent(path)
        else:
            probe = path
        mount = self.governing_mount(probe)
        if mount is None:
            return False, f"ENOENT: nothing mounted over {probe}"
        if access == BwrapAccess.READ:
            return True, f"readable via --{mount.kind} {mount.dest}"
        if mount.writable:
            return True, f"writable via --{mount.kind} {mount.dest}"
        return False, f"EROFS: --{mount.kind} {mount.dest} governs {probe}"

    def permits(self, path: str, access: str) -> bool:
        return self.explain(path, access)[0]

    # -- serialisation -----------------------------------------------------
    def to_dict(self) -> dict:
        return {
            "backend": "bwrap",
            "name": self.name,
            "mounts": [m.to_dict() for m in self.mounts],
            "enumeration_depth_limit": self.enumeration_depth_limit,
            "sorted_by_destination_length": self.sorted_by_destination_length,
            "notes": self.notes,
        }

    @classmethod
    def from_dict(cls, data: dict) -> "BwrapProfile":
        return cls(
            mounts=tuple(BwrapMount.from_dict(m) for m in data.get("mounts", [])),
            enumeration_depth_limit=data.get("enumeration_depth_limit"),
            sorted_by_destination_length=bool(data.get("sorted_by_destination_length", False)),
            name=data.get("name", "bwrap-profile"),
            notes=data.get("notes", ""),
        )

    def to_argv(self) -> list[str]:
        argv = ["bwrap"]
        for m in self.mounts:
            argv.extend(m.to_argv())
        return argv

    def sorted_by_length(self) -> "BwrapProfile":
        """Model the *sort mounts by destination length* lowering pass."""
        return BwrapProfile(
            mounts=tuple(sorted(self.mounts, key=lambda m: len(normalize_path(m.dest)))),
            enumeration_depth_limit=self.enumeration_depth_limit,
            sorted_by_destination_length=True,
            name=self.name,
            notes=self.notes,
        )

    def with_mounts(self, extra: Iterable[BwrapMount]) -> "BwrapProfile":
        return BwrapProfile(
            mounts=self.mounts + tuple(extra),
            enumeration_depth_limit=self.enumeration_depth_limit,
            sorted_by_destination_length=self.sorted_by_destination_length,
            name=self.name,
            notes=self.notes,
        )
