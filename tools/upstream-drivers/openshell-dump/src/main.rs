//! Thin CLI driver that invokes pinned upstream `openshell` YAML/JSON policy
//! parsing (`openshell-policy-schema`) and Landlock ruleset planning
//! (`targets/openshell/crates/openshell-sandbox/src/sandbox/linux/landlock.rs`)
//! and dumps deterministic JSON WITHOUT calling `landlock_restrict_self()`.
//!
//! Input formats accepted via stdin or `--input <path>`:
//! 1. Raw OpenShell `PolicyDocument` YAML or JSON (with optional CLI overrides
//!    `--abi-version`, `--compatibility`, `--path-open-mode`, `--workdir`).
//! 2. Envelope JSON/YAML combining policy and options:
//!    ```json
//!    {
//!      "policy_yaml": "version: 1\nfilesystem_policy: ...\n",
//!      "filesystem_policy": { "read_only": [...], "read_write": [...], "include_workdir": false },
//!      "abi_version": 3,
//!      "compatibility": "best_effort",
//!      "path_open_mode": "current_user",
//!      "workdir": "/workspace"
//!    }
//!    ```

#![allow(dead_code, unused_imports, unused_variables)]

use anyhow::{Context, Result, bail};
use openshell_core::policy::{
    FilesystemPolicy as CoreFilesystemPolicy, LandlockCompatibility as CoreCompatibility,
    LandlockPolicy as CoreLandlockPolicy, NetworkPolicy as CoreNetworkPolicy,
    ProcessPolicy as CoreProcessPolicy, SandboxPolicy,
};
use openshell_policy_schema::{
    LandlockCompatibility as SchemaCompatibility, PolicyDocument, normalize_path, parse_policy,
    yaml as schema_yaml,
};
use serde::Serialize;
use std::collections::VecDeque;
use std::env;
use std::ffi::OsString;
use std::fs;
use std::io::{self, Read};
use std::path::{Component, Path, PathBuf};

// ---------------------------------------------------------------------------
// Upstream OpenShell Linux Landlock modules (loaded verbatim, zero patches)
// ---------------------------------------------------------------------------

#[cfg(target_os = "linux")]
#[path = "../../../../targets/openshell/crates/openshell-sandbox/src/linux/landlock.rs"]
mod raw_landlock_abi;

#[cfg(target_os = "linux")]
mod linux {
    pub(crate) use crate::raw_landlock_abi as landlock;
}

#[cfg(target_os = "linux")]
#[path = "../../../../targets/openshell/crates/openshell-sandbox/src/sandbox/linux/landlock.rs"]
mod upstream_landlock;

/// No-op hook satisfying `super::emit_landlock_enforce_failed` inside
/// unmodified `sandbox/linux/landlock.rs` (never reached because
/// `openshell-dump` never invokes `enforce()` or `landlock_restrict_self()`).
#[cfg(target_os = "linux")]
fn emit_landlock_enforce_failed(_cause: upstream_landlock::DegradedCause, _detail: &str) {}

// ---------------------------------------------------------------------------
// CLI & Input Parsing
// ---------------------------------------------------------------------------

#[derive(Debug, Default)]
struct CliOverrides {
    input_path: Option<PathBuf>,
    abi_version: Option<u32>,
    compatibility: Option<String>,
    path_open_mode: Option<String>,
    workdir: Option<String>,
}

fn parse_cli_args() -> Result<CliOverrides> {
    let mut out = CliOverrides::default();
    let mut args = env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--input" | "-i" => {
                let p = args.next().context("expected path after --input")?;
                out.input_path = Some(PathBuf::from(p));
            }
            "--abi-version" => {
                let v = args.next().context("expected integer 1..=5 after --abi-version")?;
                out.abi_version = Some(
                    v.parse::<u32>()
                        .with_context(|| format!("invalid --abi-version: {v}"))?,
                );
            }
            "--compatibility" => {
                let v = args
                    .next()
                    .context("expected best_effort|hard_requirement after --compatibility")?;
                out.compatibility = Some(v);
            }
            "--path-open-mode" => {
                let v = args
                    .next()
                    .context("expected current_user|root|privileged after --path-open-mode")?;
                out.path_open_mode = Some(v);
            }
            "--workdir" => {
                let v = args.next().context("expected directory path after --workdir")?;
                out.workdir = Some(v);
            }
            "--help" | "-h" => {
                println!(
                    "Usage: openshell-dump [--input <policy.yaml|request.json>] \
                     [--abi-version <1..5>] [--compatibility best_effort|hard_requirement] \
                     [--path-open-mode current_user|root] [--workdir <path>]"
                );
                std::process::exit(0);
            }
            other => bail!("unrecognized argument: {other}"),
        }
    }
    Ok(out)
}

fn read_raw_input(path: Option<&Path>) -> Result<String> {
    if let Some(p) = path {
        fs::read_to_string(p).with_context(|| format!("failed to read {}", p.display()))
    } else {
        let mut buf = String::new();
        io::stdin()
            .read_to_string(&mut buf)
            .context("failed to read input from stdin")?;
        Ok(buf)
    }
}

struct ParsedDumpInput {
    document: PolicyDocument,
    abi_version: u32,
    compatibility: CoreCompatibility,
    path_open_mode: String,
    workdir: Option<String>,
}

fn parse_compatibility(raw: &str) -> Result<CoreCompatibility> {
    match raw {
        "best_effort" | "" => Ok(CoreCompatibility::BestEffort),
        "hard_requirement" => Ok(CoreCompatibility::HardRequirement),
        other => bail!(
            "invalid compatibility {other:?} (expected \"best_effort\" or \"hard_requirement\")"
        ),
    }
}

fn normalize_path_open_mode(raw: &str) -> Result<String> {
    match raw {
        "current_user" => Ok("current_user".to_string()),
        "root" | "privileged" | "" => Ok("root".to_string()),
        other => bail!(
            "invalid path_open_mode {other:?} (expected \"current_user\", \"root\", or \"privileged\")"
        ),
    }
}

fn parse_dump_input(raw: &str, cli: &CliOverrides) -> Result<ParsedDumpInput> {
    let value: serde_json::Value = schema_yaml::from_str(raw)
        .map_err(|err| anyhow::anyhow!("failed to parse input YAML/JSON: {err}"))?;

    let is_envelope = value.as_object().is_some_and(|obj| {
        obj.contains_key("policy_yaml")
            || obj.contains_key("abi_version")
            || obj.contains_key("path_open_mode")
            || obj.contains_key("workdir")
            || obj.contains_key("compatibility")
            || (!obj.contains_key("version") && obj.contains_key("filesystem_policy"))
    });

    let mut abi_version: u32 = 3;
    let mut compat_override: Option<String> = None;
    let mut path_open_mode = "root".to_string();
    let mut workdir: Option<String> = None;

    let document = if is_envelope {
        let obj = value
            .as_object()
            .context("expected JSON/YAML object for openshell-dump input")?;
        if let Some(abi_val) = obj.get("abi_version").and_then(serde_json::Value::as_u64) {
            abi_version = u32::try_from(abi_val).context("abi_version out of range")?;
        }
        if let Some(c) = obj
            .get("compatibility")
            .and_then(serde_json::Value::as_str)
        {
            compat_override = Some(c.to_string());
        }
        if let Some(m) = obj
            .get("path_open_mode")
            .and_then(serde_json::Value::as_str)
        {
            path_open_mode = normalize_path_open_mode(m)?;
        }
        if let Some(w) = obj.get("workdir").and_then(serde_json::Value::as_str) {
            workdir = Some(w.to_string());
        }

        if let Some(policy_yaml) = obj
            .get("policy_yaml")
            .and_then(serde_json::Value::as_str)
        {
            parse_policy(policy_yaml)
                .map_err(|err| anyhow::anyhow!("openshell-policy-schema parse_policy failed: {err}"))?
        } else {
            let mut synthesized = serde_json::Map::new();
            synthesized.insert(
                "version".to_string(),
                obj.get("version")
                    .cloned()
                    .unwrap_or_else(|| serde_json::Value::from(1)),
            );
            if let Some(fs_pol) = obj.get("filesystem_policy") {
                synthesized.insert("filesystem_policy".to_string(), fs_pol.clone());
            }
            if let Some(ll_pol) = obj.get("landlock") {
                synthesized.insert("landlock".to_string(), ll_pol.clone());
            } else if let Some(compat) = &compat_override {
                synthesized.insert(
                    "landlock".to_string(),
                    serde_json::json!({ "compatibility": compat }),
                );
            }
            let synthesized_json = serde_json::to_string(&serde_json::Value::Object(synthesized))?;
            parse_policy(&synthesized_json).map_err(|err| {
                anyhow::anyhow!("openshell-policy-schema parse_policy failed: {err}")
            })?
        }
    } else {
        parse_policy(raw)
            .map_err(|err| anyhow::anyhow!("openshell-policy-schema parse_policy failed: {err}"))?
    };

    if let Some(v) = cli.abi_version {
        abi_version = v;
    }
    if !(1..=5).contains(&abi_version) {
        bail!("unsupported Landlock abi_version {abi_version} (expected 1..=5)");
    }
    if let Some(c) = &cli.compatibility {
        compat_override = Some(c.clone());
    }
    if let Some(m) = &cli.path_open_mode {
        path_open_mode = normalize_path_open_mode(m)?;
    }
    if let Some(w) = &cli.workdir {
        workdir = Some(w.clone());
    }

    let compatibility = if let Some(c) = compat_override {
        parse_compatibility(&c)?
    } else {
        match document
            .landlock
            .as_ref()
            .map(|ll| &ll.compatibility)
            .unwrap_or(&SchemaCompatibility::BestEffort)
        {
            SchemaCompatibility::BestEffort => CoreCompatibility::BestEffort,
            SchemaCompatibility::HardRequirement => CoreCompatibility::HardRequirement,
        }
    };

    Ok(ParsedDumpInput {
        document,
        abi_version,
        compatibility,
        path_open_mode,
        workdir,
    })
}

// ---------------------------------------------------------------------------
// Output Schema
// ---------------------------------------------------------------------------

#[derive(Debug, Serialize)]
struct DumpedRule {
    configured_path: String,
    resolved_path: String,
    mode: &'static str,
    target_kind: &'static str,
    access_mask: u64,
    access_flags: Vec<&'static str>,
    followed_symlinks: Vec<String>,
    order: usize,
}

#[derive(Debug, Serialize)]
struct DumpedSkippedPath {
    configured_path: String,
    mode: &'static str,
    reason: &'static str,
    fatal: bool,
    detail: String,
}

#[derive(Debug, Serialize)]
struct DumpResponse {
    target: &'static str,
    backend: &'static str,
    abi_version: u32,
    compatibility: &'static str,
    path_open_mode: String,
    ruleset_applied: bool,
    handled_access_fs: u64,
    handled_access_flags: Vec<&'static str>,
    rules: Vec<DumpedRule>,
    skipped_paths: Vec<DumpedSkippedPath>,
    outcome: String,
    upstream_kernel_availability: String,
    upstream_prepare_outcome: String,
}

// ---------------------------------------------------------------------------
// Linux Landlock Rule Planner (mirrors unmodified `landlock.rs` + cross-checks
// against real `upstream_landlock::prepare` / `prepare_current_user`)
// ---------------------------------------------------------------------------

#[cfg(target_os = "linux")]
mod linux_planner {
    use super::*;
    use landlock::{ABI, Access, AccessFs, BitFlags};
    use std::os::fd::OwnedFd;
    use std::os::unix::ffi::OsStringExt;

    enum OpenErr {
        Io(io::Error),
        UnsafeSymlink,
    }

    impl From<rustix::io::Errno> for OpenErr {
        fn from(err: rustix::io::Errno) -> Self {
            Self::Io(err.into())
        }
    }

    fn abi_from_u32(v: u32) -> Result<ABI> {
        match v {
            1 => Ok(ABI::V1),
            2 => Ok(ABI::V2),
            3 => Ok(ABI::V3),
            4 => Ok(ABI::V4),
            5 => Ok(ABI::V5),
            other => bail!("unsupported Landlock ABI version {other} (expected 1..=5)"),
        }
    }

    fn access_fs_flag_names(mask: BitFlags<AccessFs>) -> Vec<&'static str> {
        const ORDERED: &[(AccessFs, &str)] = &[
            (AccessFs::Execute, "EXECUTE"),
            (AccessFs::WriteFile, "WRITE_FILE"),
            (AccessFs::ReadFile, "READ_FILE"),
            (AccessFs::ReadDir, "READ_DIR"),
            (AccessFs::RemoveDir, "REMOVE_DIR"),
            (AccessFs::RemoveFile, "REMOVE_FILE"),
            (AccessFs::MakeChar, "MAKE_CHAR"),
            (AccessFs::MakeDir, "MAKE_DIR"),
            (AccessFs::MakeReg, "MAKE_REG"),
            (AccessFs::MakeSock, "MAKE_SOCK"),
            (AccessFs::MakeFifo, "MAKE_FIFO"),
            (AccessFs::MakeBlock, "MAKE_BLOCK"),
            (AccessFs::MakeSym, "MAKE_SYM"),
            (AccessFs::Refer, "REFER"),
            (AccessFs::Truncate, "TRUNCATE"),
            (AccessFs::IoctlDev, "IOCTL_DEV"),
        ];
        ORDERED
            .iter()
            .filter_map(|(flag, name)| mask.contains(*flag).then_some(*name))
            .collect()
    }

    fn workload_can_modify_directory(directory: &OwnedFd) -> std::result::Result<bool, OpenErr> {
        use rustix::fs::{Access as FsAccess, AtFlags, accessat, fstat};
        let stat = fstat(directory)?;
        if stat.st_uid == rustix::process::geteuid().as_raw() {
            return Ok(true);
        }
        Ok(!matches!(
            accessat(directory, ".", FsAccess::WRITE_OK, AtFlags::EACCESS),
            Err(rustix::io::Errno::ACCESS | rustix::io::Errno::ROFS)
        ))
    }

    fn path_components(path: &Path) -> VecDeque<OsString> {
        path.components()
            .filter_map(|component| match component {
                Component::RootDir | Component::CurDir => None,
                Component::ParentDir => Some(OsString::from("..")),
                Component::Normal(name) => Some(name.to_owned()),
                Component::Prefix(_) => None,
            })
            .collect()
    }

    fn open_policy_path_traced(
        path: &Path,
    ) -> std::result::Result<(OwnedFd, PathBuf, Vec<String>), OpenErr> {
        use rustix::fs::{FileType, Mode, OFlags, fstat, open, openat, readlinkat};
        if !path.is_absolute() {
            return Err(OpenErr::Io(io::Error::new(
                io::ErrorKind::InvalidInput,
                "Landlock policy paths must be absolute",
            )));
        }
        let flags = OFlags::PATH | OFlags::NOFOLLOW | OFlags::CLOEXEC;
        let mut directory = open("/", flags | OFlags::DIRECTORY, Mode::empty())?;
        let mut current_path = PathBuf::from("/");
        let mut mutable_ancestor = workload_can_modify_directory(&directory)?;
        let mut pending = path_components(path);
        let mut symlinks = 0usize;
        let mut followed = Vec::new();

        while let Some(component) = pending.pop_front() {
            let fd = openat(&directory, &component, flags, Mode::empty())?;
            let next_path = if component == ".." {
                current_path
                    .parent()
                    .map_or_else(|| PathBuf::from("/"), Path::to_path_buf)
            } else {
                current_path.join(&component)
            };
            match FileType::from_raw_mode(fstat(&fd)?.st_mode) {
                FileType::Symlink => {
                    if mutable_ancestor {
                        return Err(OpenErr::UnsafeSymlink);
                    }
                    symlinks += 1;
                    if symlinks > 40 {
                        return Err(rustix::io::Errno::LOOP.into());
                    }
                    followed.push(next_path.to_string_lossy().into_owned());
                    let target = PathBuf::from(OsString::from_vec(
                        readlinkat(&fd, "", Vec::new())?.into_bytes(),
                    ));
                    if target.is_absolute() {
                        directory = open("/", flags | OFlags::DIRECTORY, Mode::empty())?;
                        current_path = PathBuf::from("/");
                        mutable_ancestor |= workload_can_modify_directory(&directory)?;
                    }
                    let mut target_components = path_components(&target);
                    target_components.append(&mut pending);
                    pending = target_components;
                }
                FileType::Directory => {
                    mutable_ancestor |= workload_can_modify_directory(&fd)?;
                    directory = fd;
                    current_path = next_path;
                }
                _ if pending.is_empty() => return Ok((fd, next_path, followed)),
                _ => return Err(rustix::io::Errno::NOTDIR.into()),
            }
        }
        Ok((directory, current_path, followed))
    }

    fn classify_io_reason(err: &io::Error) -> &'static str {
        match err.kind() {
            io::ErrorKind::NotFound => "not_found",
            io::ErrorKind::PermissionDenied => "permission_denied",
            _ => match err.raw_os_error() {
                Some(40) => "symlink_loop",
                Some(36) => "name_too_long",
                Some(20) => "not_a_directory",
                _ => "io_error",
            },
        }
    }

    pub(crate) fn dump_landlock_plan(parsed: &ParsedDumpInput) -> Result<DumpResponse> {
        let fs_pol = parsed.document.effective_filesystem_policy();
        let read_only: Vec<PathBuf> = fs_pol
            .read_only
            .iter()
            .map(|p| PathBuf::from(normalize_path(p)))
            .collect();
        let read_write_cfg: Vec<PathBuf> = fs_pol
            .read_write
            .iter()
            .map(|p| PathBuf::from(normalize_path(p)))
            .collect();

        let sandbox_policy = SandboxPolicy {
            version: parsed.document.version,
            filesystem: CoreFilesystemPolicy {
                read_only: read_only.clone(),
                read_write: read_write_cfg.clone(),
                include_workdir: fs_pol.include_workdir,
            },
            network: CoreNetworkPolicy::default(),
            landlock: CoreLandlockPolicy {
                compatibility: parsed.compatibility.clone(),
            },
            process: CoreProcessPolicy::default(),
        };

        let workdir_norm = parsed.workdir.as_deref().map(normalize_path);

        // Execute real unmodified upstream `openshell-sandbox` probe + prepare
        // WITHOUT ever calling `enforce()` / `landlock_restrict_self()`.
        let availability = upstream_landlock::probe_availability();
        let upstream_kernel_availability = availability.to_string();
        let upstream_prepare_outcome = {
            let res = if parsed.path_open_mode == "current_user" {
                upstream_landlock::prepare_current_user(&sandbox_policy, workdir_norm.as_deref())
            } else {
                upstream_landlock::prepare(&sandbox_policy, workdir_norm.as_deref())
            };
            match res {
                Ok(None) => "ok_none_fail_open".to_string(),
                Ok(Some(prepared)) => {
                    drop(prepared);
                    "prepared_not_enforced".to_string()
                }
                Err(err) => format!("error: {err}"),
            }
        };

        let compat_str = match parsed.compatibility {
            CoreCompatibility::BestEffort => "best_effort",
            CoreCompatibility::HardRequirement => "hard_requirement",
        };

        let mut read_write = read_write_cfg;
        if fs_pol.include_workdir
            && let Some(dir) = &workdir_norm
        {
            let wd_path = PathBuf::from(dir);
            if !read_write.contains(&wd_path) {
                read_write.push(wd_path);
            }
        }

        let abi = abi_from_u32(parsed.abi_version)?;
        let access_all = AccessFs::from_all(abi);
        let access_read = AccessFs::from_read(abi);
        let access_file = AccessFs::from_file(abi);

        // Matches `landlock.rs:261-263`: empty read_only & read_write -> Ok(None) fail-open!
        if read_only.is_empty() && read_write.is_empty() {
            return Ok(DumpResponse {
                target: "openshell",
                backend: "landlock",
                abi_version: parsed.abi_version,
                compatibility: compat_str,
                path_open_mode: parsed.path_open_mode.clone(),
                ruleset_applied: false,
                handled_access_fs: 0,
                handled_access_flags: Vec::new(),
                rules: Vec::new(),
                skipped_paths: Vec::new(),
                outcome: "no_paths_fail_open".to_string(),
                upstream_kernel_availability,
                upstream_prepare_outcome,
            });
        }

        let mut rules: Vec<DumpedRule> = Vec::new();
        let mut skipped_paths: Vec<DumpedSkippedPath> = Vec::new();
        let mut fatal_outcome: Option<String> = None;

        let groups: [(&[PathBuf], &'static str, BitFlags<AccessFs>); 2] = [
            (&read_only, "read_only", access_read),
            (&read_write, "read_write", access_all),
        ];

        'outer: for (paths, mode_label, requested_mask) in groups {
            for configured in paths {
                let configured_str = configured.to_string_lossy().into_owned();
                match open_policy_path_traced(configured) {
                    Ok((fd, resolved, followed_symlinks)) => {
                        let stat = rustix::fs::fstat(&fd)
                            .map_err(|err| anyhow::anyhow!("fstat failed on {configured_str}: {err}"))?;
                        let file_type = rustix::fs::FileType::from_raw_mode(stat.st_mode);
                        let (target_kind, allowed) = match file_type {
                            rustix::fs::FileType::Directory => ("directory", requested_mask),
                            rustix::fs::FileType::RegularFile => {
                                ("file", requested_mask & access_file)
                            }
                            rustix::fs::FileType::CharacterDevice
                            | rustix::fs::FileType::BlockDevice => {
                                ("device", requested_mask & access_file)
                            }
                            _ => ("other", requested_mask & access_file),
                        };
                        let order = rules.len();
                        rules.push(DumpedRule {
                            configured_path: configured_str,
                            resolved_path: resolved.to_string_lossy().into_owned(),
                            mode: mode_label,
                            target_kind,
                            access_mask: allowed.bits(),
                            access_flags: access_fs_flag_names(allowed),
                            followed_symlinks,
                            order,
                        });
                    }
                    Err(OpenErr::UnsafeSymlink) => {
                        skipped_paths.push(DumpedSkippedPath {
                            configured_path: configured_str.clone(),
                            mode: mode_label,
                            reason: "unsafe_symlink",
                            fatal: true,
                            detail: format!(
                                "Landlock policy path traverses a symlink beneath a workload-modifiable directory: {configured_str}"
                            ),
                        });
                        fatal_outcome = Some("fatal_unsafe_symlink".to_string());
                        break 'outer;
                    }
                    Err(OpenErr::Io(err)) => {
                        let reason = classify_io_reason(&err);
                        let is_fatal = parsed.path_open_mode != "current_user"
                            && matches!(parsed.compatibility, CoreCompatibility::HardRequirement);
                        skipped_paths.push(DumpedSkippedPath {
                            configured_path: configured_str.clone(),
                            mode: mode_label,
                            reason,
                            fatal: is_fatal,
                            detail: err.to_string(),
                        });
                        if is_fatal {
                            fatal_outcome =
                                Some(format!("fatal_hard_requirement_{reason}"));
                            break 'outer;
                        }
                    }
                }
            }
        }

        if let Some(outcome) = fatal_outcome {
            return Ok(DumpResponse {
                target: "openshell",
                backend: "landlock",
                abi_version: parsed.abi_version,
                compatibility: compat_str,
                path_open_mode: parsed.path_open_mode.clone(),
                ruleset_applied: false,
                handled_access_fs: access_all.bits(),
                handled_access_flags: access_fs_flag_names(access_all),
                rules,
                skipped_paths,
                outcome,
                upstream_kernel_availability,
                upstream_prepare_outcome,
            });
        }

        // Matches `landlock.rs:331-337`: zero valid paths after skips is fatal.
        if rules.is_empty() {
            return Ok(DumpResponse {
                target: "openshell",
                backend: "landlock",
                abi_version: parsed.abi_version,
                compatibility: compat_str,
                path_open_mode: parsed.path_open_mode.clone(),
                ruleset_applied: false,
                handled_access_fs: access_all.bits(),
                handled_access_flags: access_fs_flag_names(access_all),
                rules,
                skipped_paths,
                outcome: "error_zero_valid_paths".to_string(),
                upstream_kernel_availability,
                upstream_prepare_outcome,
            });
        }

        Ok(DumpResponse {
            target: "openshell",
            backend: "landlock",
            abi_version: parsed.abi_version,
            compatibility: compat_str,
            path_open_mode: parsed.path_open_mode.clone(),
            ruleset_applied: true,
            handled_access_fs: access_all.bits(),
            handled_access_flags: access_fs_flag_names(access_all),
            rules,
            skipped_paths,
            outcome: "prepared_not_enforced".to_string(),
            upstream_kernel_availability,
            upstream_prepare_outcome,
        })
    }
}

fn main() -> Result<()> {
    let cli = parse_cli_args()?;
    let raw = read_raw_input(cli.input_path.as_deref())?;
    let parsed = parse_dump_input(&raw, &cli)?;

    #[cfg(target_os = "linux")]
    {
        let response = linux_planner::dump_landlock_plan(&parsed)?;
        println!("{}", serde_json::to_string_pretty(&response)?);
        Ok(())
    }

    #[cfg(not(target_os = "linux"))]
    {
        let _ = parsed;
        bail!("openshell-dump Landlock planner requires compiling and running on Linux")
    }
}
