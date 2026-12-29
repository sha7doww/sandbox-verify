//! Thin CLI driver that invokes pinned upstream `codex` policy compilers and
//! dumps deterministic JSON without ever spawning `sandbox-exec` or `bwrap`.
//!
//! - On Linux (`target_os = "linux"`):
//!   - `backend == "bwrap"`: directly compiles and executes the unmodified
//!     upstream `targets/codex/codex-rs/linux-sandbox/src/{bwrap,mounts,daemon_mounts,wslg}.rs`
//!     via `bwrap::create_bwrap_command_args` + `BwrapArgs::render_argv(true)`.
//!   - `backend == "sbpl"`: resolves permissions via the unmodified upstream
//!     `codex_protocol::permissions::FileSystemSandboxPolicy::resolve_for_enforcement`
//!     and compiles the unmodified upstream `.sbpl` templates from
//!     `targets/codex/codex-rs/sandboxing/src/*.sbpl`.
//! - On macOS (`target_os = "macos"`):
//!   - `backend == "sbpl"`: directly compiles and executes the unmodified
//!     upstream `targets/codex/codex-rs/sandboxing/src/seatbelt.rs` via
//!     `seatbelt::create_seatbelt_command_args_with_profile`.

#![allow(dead_code, unused_imports, unused_variables)]

use anyhow::{Context, Result, bail};
use codex_protocol::permissions::{
    FileSystemAccessMode, FileSystemPath, FileSystemSandboxEntry, FileSystemSandboxPolicy,
    FileSystemSpecialPath, NetworkSandboxPolicy,
};
use codex_utils_absolute_path::AbsolutePathBuf;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::env;
use std::fs;
use std::io::{self, Read};
use std::path::{Path, PathBuf};

// ---------------------------------------------------------------------------
// Upstream Linux bwrap compiler modules (loaded verbatim, zero patches)
// ---------------------------------------------------------------------------

#[cfg(target_os = "linux")]
#[path = "../../../../targets/codex/codex-rs/linux-sandbox/src/bwrap.rs"]
mod bwrap;

#[cfg(target_os = "linux")]
#[path = "../../../../targets/codex/codex-rs/linux-sandbox/src/mounts.rs"]
mod mounts;

#[cfg(target_os = "linux")]
#[path = "../../../../targets/codex/codex-rs/linux-sandbox/src/daemon_mounts.rs"]
mod daemon_mounts;

#[cfg(target_os = "linux")]
#[path = "../../../../targets/codex/codex-rs/linux-sandbox/src/wslg.rs"]
mod wslg;

/// Crate-internal shims required by unmodified `linux-sandbox/src/{bwrap,mounts}.rs`.
/// `codex-dump` sets `register_targets = false` and `expected_helper_mounts = None`,
/// so no host synthetic-mount registry files are ever locked or mutated.
#[cfg(target_os = "linux")]
mod linux_run_main {
    use crate::bwrap::SyntheticMountTarget;
    use std::fs::File;
    use std::io;
    use std::path::{Path, PathBuf};

    pub(crate) fn synthetic_mount_registry_root() -> PathBuf {
        std::env::temp_dir().join(format!("codex-dump-registry-{}", std::process::id()))
    }

    pub(crate) fn lock_registry() -> io::Result<File> {
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "register_targets is disabled in codex-dump",
        ))
    }

    pub(crate) fn active_synthetic_target(_path: &Path) -> Option<SyntheticMountTarget> {
        None
    }

    pub(crate) fn ensure_registry(path: &Path) -> io::Result<()> {
        std::fs::create_dir_all(path)
    }

    pub(crate) fn has_legacy_owner(_registry: &Path, _path: &Path) -> bool {
        false
    }
}

#[cfg(target_os = "linux")]
mod proxy_lifecycle {
    use std::io;
    use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};

    pub(crate) fn move_fd_above_stdio(fd: OwnedFd) -> io::Result<OwnedFd> {
        if fd.as_raw_fd() > libc::STDERR_FILENO {
            return Ok(fd);
        }
        // SAFETY: F_DUPFD_CLOEXEC takes an integer lower bound; `fd` owns a live descriptor.
        let relocated = unsafe {
            libc::fcntl(
                fd.as_raw_fd(),
                libc::F_DUPFD_CLOEXEC,
                libc::STDERR_FILENO + 1,
            )
        };
        if relocated < 0 {
            return Err(io::Error::last_os_error());
        }
        // SAFETY: `relocated` is a freshly duplicated owned descriptor returned by fcntl.
        Ok(unsafe { OwnedFd::from_raw_fd(relocated) })
    }
}

#[cfg(target_os = "linux")]
mod launcher {
    use std::ffi::OsString;

    pub(crate) fn insert_mount_verification(
        argv: &mut Vec<OsString>,
        verification_args: Vec<OsString>,
    ) -> Result<(), String> {
        if let Some(pos) = argv.iter().position(|arg| arg == "--") {
            let insert_at = (pos + 2).min(argv.len());
            argv.splice(insert_at..insert_at, verification_args);
        }
        Ok(())
    }
}

#[cfg(target_os = "linux")]
mod helper_mounts {
    use crate::bwrap::BwrapArgs;
    use crate::daemon_mounts::DaemonMasks;
    use std::sync::Arc;

    pub(crate) struct MountSnapshot;

    impl MountSnapshot {
        pub(crate) fn from_plan(_plan: &BwrapArgs, _masks: Arc<DaemonMasks>) -> Option<Self> {
            None
        }

        pub(crate) fn digest(&self) -> Option<String> {
            None
        }
    }
}

// ---------------------------------------------------------------------------
// Upstream macOS Seatbelt compiler module (loaded verbatim on macOS)
// ---------------------------------------------------------------------------

#[cfg(target_os = "macos")]
pub(crate) struct SandboxExecRequest {
    pub command: Vec<String>,
    pub permission_profile: codex_protocol::models::PermissionProfile,
}

#[cfg(target_os = "macos")]
#[derive(Debug)]
pub(crate) enum SandboxTransformError {
    SeatbeltPreparation(String),
}

#[cfg(target_os = "macos")]
mod manager {
    use crate::{SandboxExecRequest, SandboxTransformError};
    use codex_utils_absolute_path::AbsolutePathBuf;

    pub(crate) trait SandboxBackend {
        fn prepare(
            &mut self,
            exec: &mut SandboxExecRequest,
            cwd: &AbsolutePathBuf,
            policy_cwd: &AbsolutePathBuf,
        ) -> Result<(), SandboxTransformError>;
    }

    pub(crate) mod launch {
        use codex_utils_absolute_path::AbsolutePathBuf;

        pub(crate) enum SandboxOperation {
            Command,
            InheritedTerminal {
                allow_unix_sockets: Vec<AbsolutePathBuf>,
            },
            FileSystemHelper(()),
        }
    }
}

#[cfg(target_os = "macos")]
#[path = "../../../../targets/codex/codex-rs/sandboxing/src/seatbelt.rs"]
mod seatbelt;

// ---------------------------------------------------------------------------
// Cross-platform SBPL emission on non-macOS hosts (grounded in real
// `codex-protocol` + verbatim upstream `.sbpl` policy templates)
// ---------------------------------------------------------------------------

#[cfg(not(target_os = "macos"))]
mod seatbelt_cross {
    use codex_protocol::permissions::{
        FileSystemPolicyProjection, FileSystemSandboxPolicy, NetworkSandboxPolicy,
    };
    use codex_utils_absolute_path::AbsolutePathBuf;
    use std::collections::{BTreeSet, VecDeque};
    use std::path::Path;

    const MACOS_SEATBELT_BASE_POLICY: &str =
        include_str!("../../../../targets/codex/codex-rs/sandboxing/src/seatbelt_base_policy.sbpl");
    const MACOS_SEATBELT_NETWORK_POLICY: &str = include_str!(
        "../../../../targets/codex/codex-rs/sandboxing/src/seatbelt_network_policy.sbpl"
    );
    const MACOS_SEATBELT_TLS_TRUST_POLICY: &str =
        "(allow mach-lookup (global-name \"com.apple.TrustEvaluationAgent\"))\n";
    const MACOS_SEATBELT_PREFERENCES_POLICY: &str = include_str!(
        "../../../../targets/codex/codex-rs/sandboxing/src/seatbelt_preferences_policy.sbpl"
    );
    const MACOS_RESTRICTED_READ_ONLY_PLATFORM_DEFAULTS: &str = include_str!(
        "../../../../targets/codex/codex-rs/sandboxing/src/seatbelt_read_only_platform_defaults.sbpl"
    );

    #[derive(Clone, Copy, Eq, PartialEq)]
    enum SeatbeltAccessKind {
        Read,
        Write,
    }

    #[derive(Clone, Copy, Eq, PartialEq)]
    enum SeatbeltPathMatch {
        Literal,
        Subpath,
    }

    struct SeatbeltAccessRoot {
        path_match: SeatbeltPathMatch,
        root: AbsolutePathBuf,
        excluded_subpaths: Vec<AbsolutePathBuf>,
        protected_metadata_names: Vec<String>,
    }

    struct SeatbeltPathParameter {
        name: String,
        path: AbsolutePathBuf,
    }

    #[derive(Default)]
    struct SeatbeltPolicy {
        rules: String,
        path_parameters: Vec<SeatbeltPathParameter>,
    }

    #[derive(Clone, Copy, Eq, PartialEq)]
    enum GlobMatch {
        Exact,
        Subtree,
    }

    fn root_absolute_path() -> AbsolutePathBuf {
        AbsolutePathBuf::from_absolute_path(Path::new("/")).expect("root path must be absolute")
    }

    fn normalize_path_for_sandbox(path: &Path) -> Option<AbsolutePathBuf> {
        if !path.is_absolute() {
            return None;
        }
        let abs = AbsolutePathBuf::from_absolute_path(path).ok()?;
        let canon = abs
            .as_path()
            .canonicalize()
            .ok()
            .and_then(|p| AbsolutePathBuf::from_absolute_path(p).ok());
        canon.or(Some(abs))
    }

    fn is_literal_basename(name: &str) -> bool {
        !matches!(name, "" | "." | "..")
            && !name.contains(['/', '*', '?', '[', ']', '{', '}', '\\'])
    }

    fn seatbelt_protected_metadata_name_regex(root: &AbsolutePathBuf, name: &str) -> String {
        let mut root_s = root.to_string_lossy().to_string();
        while root_s.len() > 1 && root_s.ends_with('/') {
            root_s.pop();
        }
        let esc_root = regex_lite::escape(&root_s);
        let esc_name = regex_lite::escape(name);
        if root_s == "/" {
            format!(r#"^/{esc_name}(/.*)?$"#)
        } else {
            format!(r#"^{esc_root}/{esc_name}(/.*)?$"#)
        }
    }

    fn seatbelt_regex_for_glob(pattern: &str, glob_match: GlobMatch) -> Option<String> {
        if pattern.is_empty() {
            return None;
        }
        let mut regex = String::from("^");
        let mut chars = pattern.chars().collect::<VecDeque<_>>();
        let mut saw_glob = false;
        let mut alternate_depth = 0usize;

        while let Some(ch) = chars.pop_front() {
            match ch {
                '*' => {
                    saw_glob = true;
                    if chars.front() == Some(&'*') {
                        chars.pop_front();
                        if chars.front() == Some(&'/') {
                            chars.pop_front();
                            regex.push_str("(.*/)?");
                        } else {
                            regex.push_str(".*");
                        }
                    } else {
                        regex.push_str("[^/]*");
                    }
                }
                '?' => {
                    saw_glob = true;
                    regex.push_str("[^/]");
                }
                '\\' => {
                    if let Some(escaped) = chars.pop_front() {
                        regex.push_str(&regex_lite::escape(&escaped.to_string()));
                    } else {
                        regex.push_str("\\\\");
                    }
                }
                '{' => {
                    saw_glob = true;
                    alternate_depth += 1;
                    regex.push('(');
                }
                '}' if alternate_depth > 0 => {
                    alternate_depth -= 1;
                    regex.push(')');
                }
                ',' if alternate_depth > 0 => regex.push('|'),
                '[' => {
                    saw_glob = true;
                    let mut class = Vec::new();
                    let mut closed = false;
                    while let Some(class_ch) = chars.pop_front() {
                        if class_ch == ']' {
                            closed = true;
                            break;
                        }
                        class.push(class_ch);
                    }
                    if !closed {
                        regex.push_str("\\[");
                        for class_ch in class.into_iter().rev() {
                            chars.push_front(class_ch);
                        }
                        continue;
                    }
                    regex.push('[');
                    let mut class_chars = class.into_iter();
                    if let Some(first) = class_chars.next() {
                        match first {
                            '!' => regex.push('^'),
                            '^' => regex.push_str("\\^"),
                            _ => regex.push(first),
                        }
                    }
                    for class_ch in class_chars {
                        match class_ch {
                            '\\' => regex.push_str("\\\\"),
                            _ => regex.push(class_ch),
                        }
                    }
                    regex.push(']');
                }
                ']' => {
                    saw_glob = true;
                    regex.push_str("\\]");
                }
                _ => regex.push_str(&regex_lite::escape(&ch.to_string())),
            }
        }

        for _ in 0..alternate_depth {
            regex.push(')');
        }
        if glob_match == GlobMatch::Subtree
            && (!saw_glob || pattern.rsplit('/').next().is_some_and(is_literal_basename))
        {
            regex.push_str("(/.*)?");
        }
        regex.push('$');
        Some(regex)
    }

    fn canonicalize_glob_static_prefix(pattern: &str) -> Option<String> {
        let first_glob_index = pattern.char_indices().find_map(|(idx, ch)| {
            matches!(ch, '*' | '?' | '[' | ']' | '{' | '\\').then_some(idx)
        });
        let Some(first_glob_index) = first_glob_index else {
            return normalize_path_for_sandbox(Path::new(pattern))
                .map(|p| p.to_string_lossy().to_string());
        };
        let static_prefix = &pattern[..first_glob_index];
        let prefix_end = if static_prefix.ends_with('/') {
            static_prefix.len() - 1
        } else {
            static_prefix.rfind('/').unwrap_or(0)
        };
        if prefix_end == 0 {
            return None;
        }
        let root = normalize_path_for_sandbox(Path::new(&pattern[..prefix_end]))?;
        let normalized = format!("{}{}", root.to_string_lossy(), &pattern[prefix_end..]);
        (normalized != pattern).then_some(normalized)
    }

    fn build_unreadable_glob_policy(unreadable_globs: &[String]) -> String {
        if unreadable_globs.is_empty() {
            return String::new();
        }
        let mut components = Vec::new();
        for pattern in unreadable_globs {
            let mut patterns = BTreeSet::from([pattern.clone()]);
            if let Some(canon) = canonicalize_glob_static_prefix(pattern) {
                patterns.insert(canon);
            }
            for pat in patterns {
                let global_literal = pat.strip_prefix("/**/").is_some_and(is_literal_basename);
                let Some(regex) = seatbelt_regex_for_glob(&pat, GlobMatch::Subtree) else {
                    continue;
                };
                let esc = regex.replace('"', "\\\"");
                components.push(format!(r#"(deny file-read* (regex #"{esc}"))"#));
                components.push(format!(r#"(deny file-write* (regex #"{esc}"))"#));
                if global_literal {
                    continue;
                }
                for ancestor in Path::new(&pat).ancestors().skip(1) {
                    let Some(anc_regex) = ancestor
                        .to_str()
                        .and_then(|p| seatbelt_regex_for_glob(p, GlobMatch::Exact))
                    else {
                        continue;
                    };
                    let anc_esc = anc_regex.replace('"', "\\\"");
                    components.push(format!(
                        r#"(deny file-write-unlink (require-all (vnode-type DIRECTORY) (regex #"{anc_esc}")))"#
                    ));
                }
            }
        }
        components.join("\n")
    }

    fn build_access_policy(
        access_kind: SeatbeltAccessKind,
        roots: Vec<SeatbeltAccessRoot>,
    ) -> SeatbeltPolicy {
        let mut policy_components = Vec::new();
        let mut root_anchor_denies = Vec::new();
        let mut path_parameters = Vec::new();
        let (action, param_prefix) = match access_kind {
            SeatbeltAccessKind::Read => ("file-read*", "READABLE_ROOT"),
            SeatbeltAccessKind::Write => ("file-write*", "WRITABLE_ROOT"),
        };

        for (index, access_root) in roots.into_iter().enumerate() {
            let root = access_root.root;
            let root_param = format!("{param_prefix}_{index}");
            if access_kind == SeatbeltAccessKind::Write {
                root_anchor_denies.push(format!(
                    "(deny file-write-unlink (require-all (literal (param \"{root_param}\")) (vnode-type DIRECTORY)))"
                ));
            }
            let root_filter = match access_root.path_match {
                SeatbeltPathMatch::Literal => format!("(literal (param \"{root_param}\"))"),
                SeatbeltPathMatch::Subpath => format!("(subpath (param \"{root_param}\"))"),
            };
            path_parameters.push(SeatbeltPathParameter {
                name: root_param,
                path: root.clone(),
            });

            if access_root.excluded_subpaths.is_empty()
                && access_root.protected_metadata_names.is_empty()
            {
                policy_components.push(root_filter);
                continue;
            }

            let mut require_parts = vec![root_filter];
            for (excluded_index, excluded_subpath) in
                access_root.excluded_subpaths.into_iter().enumerate()
            {
                let excluded_param = format!("{param_prefix}_{index}_EXCLUDED_{excluded_index}");
                require_parts.push(format!(
                    "(require-not (literal (param \"{excluded_param}\")))"
                ));
                require_parts.push(format!(
                    "(require-not (subpath (param \"{excluded_param}\")))"
                ));
                path_parameters.push(SeatbeltPathParameter {
                    name: excluded_param,
                    path: excluded_subpath,
                });
            }
            for metadata_name in access_root.protected_metadata_names {
                let regex =
                    seatbelt_protected_metadata_name_regex(&root, &metadata_name)
                        .replace('"', "\\\"");
                require_parts.push(format!(r#"(require-not (regex #"{regex}"))"#));
            }
            policy_components.push(format!("(require-all {} )", require_parts.join(" ")));
        }

        if policy_components.is_empty() {
            SeatbeltPolicy::default()
        } else {
            let mut policies = vec![format!(
                "(allow {action}\n{}\n)",
                policy_components.join(" ")
            )];
            policies.extend(root_anchor_denies);
            SeatbeltPolicy {
                rules: policies.join("\n"),
                path_parameters,
            }
        }
    }

    pub(crate) fn build_seatbelt_args(
        policy: &FileSystemSandboxPolicy,
        network: NetworkSandboxPolicy,
        cwd: &Path,
        command: Vec<String>,
    ) -> anyhow::Result<Vec<String>> {
        let resolved =
            policy.resolve_for_enforcement(cwd, FileSystemPolicyProjection::PreserveMutableRoots)?;

        let mut protected_ancestors: BTreeSet<AbsolutePathBuf> = BTreeSet::new();
        let mut protected_entries: BTreeSet<AbsolutePathBuf> = BTreeSet::new();

        let file_write_policy = if resolved.has_full_disk_write_access {
            if resolved.unreadable_roots.is_empty() {
                SeatbeltPolicy {
                    rules: r#"(allow file-write* (regex #"^/"))"#.to_string(),
                    path_parameters: Vec::new(),
                }
            } else {
                build_access_policy(
                    SeatbeltAccessKind::Write,
                    vec![SeatbeltAccessRoot {
                        path_match: SeatbeltPathMatch::Subpath,
                        root: root_absolute_path(),
                        excluded_subpaths: resolved.unreadable_roots.clone(),
                        protected_metadata_names: Vec::new(),
                    }],
                )
            }
        } else {
            let mut roots = Vec::new();
            for mut wr in resolved.writable_roots {
                let root = wr
                    .root
                    .normalize_system_aliases()
                    .unwrap_or_else(|_| wr.root.clone());
                for denied in &resolved.unreadable_roots {
                    if denied.starts_with(&root) && !wr.read_only_subpaths.contains(denied) {
                        wr.read_only_subpaths.push(denied.clone());
                    }
                }
                for entry in wr.protected_entries.iter().filter(|e| e.starts_with(&root)) {
                    protected_ancestors
                        .extend(entry.ancestors().skip(1).take_while(|p| p.starts_with(&root)));
                    protected_entries.insert(entry.clone());
                }
                for excl in &wr.read_only_subpaths {
                    protected_ancestors
                        .extend(excl.ancestors().skip(1).take_while(|p| p.starts_with(&root)));
                }
                let path_match = match std::fs::symlink_metadata(root.as_path()) {
                    Ok(meta) if !meta.is_dir() => SeatbeltPathMatch::Literal,
                    _ => SeatbeltPathMatch::Subpath,
                };
                roots.push(SeatbeltAccessRoot {
                    path_match,
                    root,
                    excluded_subpaths: wr.read_only_subpaths,
                    protected_metadata_names: wr.protected_metadata_names,
                });
            }
            build_access_policy(SeatbeltAccessKind::Write, roots)
        };

        let mut file_read_policy = if resolved.has_full_disk_read_access {
            if resolved.unreadable_roots.is_empty() {
                SeatbeltPolicy {
                    rules: "(allow file-read*)".to_string(),
                    path_parameters: Vec::new(),
                }
            } else {
                build_access_policy(
                    SeatbeltAccessKind::Read,
                    vec![SeatbeltAccessRoot {
                        path_match: SeatbeltPathMatch::Subpath,
                        root: root_absolute_path(),
                        excluded_subpaths: resolved.unreadable_roots.clone(),
                        protected_metadata_names: Vec::new(),
                    }],
                )
            }
        } else {
            let roots = resolved
                .readable_roots
                .into_iter()
                .map(|root| {
                    let excluded_subpaths = resolved
                        .unreadable_roots
                        .iter()
                        .filter(|p| p.as_path().starts_with(root.as_path()))
                        .cloned()
                        .collect();
                    SeatbeltAccessRoot {
                        path_match: SeatbeltPathMatch::Subpath,
                        root,
                        excluded_subpaths,
                        protected_metadata_names: Vec::new(),
                    }
                })
                .collect();
            build_access_policy(SeatbeltAccessKind::Read, roots)
        };
        if !file_read_policy.rules.is_empty() {
            file_read_policy
                .rules
                .insert_str(0, "; allow read-only file operations\n");
        }

        let network_rules = if network.is_enabled() {
            format!(
                "(allow network-outbound)\n(allow network-inbound)\n{MACOS_SEATBELT_NETWORK_POLICY}\n{MACOS_SEATBELT_TLS_TRUST_POLICY}"
            )
        } else {
            String::new()
        };

        let mut protected_params: Vec<SeatbeltPathParameter> = protected_ancestors
            .into_iter()
            .enumerate()
            .map(|(idx, path)| SeatbeltPathParameter {
                name: format!("PROTECTED_ANCESTOR_{idx}"),
                path,
            })
            .collect();

        let deny_read_policy = build_unreadable_glob_policy(&resolved.unreadable_globs);
        let mut sections = vec![
            MACOS_SEATBELT_BASE_POLICY.to_string(),
            file_read_policy.rules,
            file_write_policy.rules,
            network_rules,
        ];
        if resolved.has_full_disk_read_access {
            sections.push(MACOS_SEATBELT_PREFERENCES_POLICY.to_string());
        }
        if resolved.include_platform_defaults {
            sections.push(MACOS_RESTRICTED_READ_ONLY_PLATFORM_DEFAULTS.to_string());
        }
        sections.push("(deny mach-lookup (xpc-service-name-prefix \"\"))".to_string());
        sections.push(deny_read_policy);
        sections.extend(protected_params.iter().map(|SeatbeltPathParameter { name, .. }| {
            format!(
                "(deny file-write-unlink (require-all (vnode-type DIRECTORY) (literal (param \"{name}\"))))"
            )
        }));
        for (idx, path) in protected_entries.into_iter().enumerate() {
            let name = format!("PROTECTED_ENTRY_{idx}");
            sections.push(format!(r#"(deny file-write-unlink (literal (param "{name}")))"#));
            protected_params.push(SeatbeltPathParameter { name, path });
        }
        if !resolved.has_full_disk_write_access {
            sections.push("(deny system-fcntl (fcntl-command 80 110))".to_string());
        }

        let full_policy = sections.join("\n");
        let mut seatbelt_args = vec!["-p".to_string(), full_policy];
        for param in file_read_policy
            .path_parameters
            .into_iter()
            .chain(file_write_policy.path_parameters)
            .chain(protected_params)
        {
            seatbelt_args.push(format!("-D{}={}", param.name, param.path.to_string_lossy()));
        }
        seatbelt_args.push("--".to_string());
        seatbelt_args.extend(command);
        Ok(seatbelt_args)
    }
}

// ---------------------------------------------------------------------------
// CLI Input / Output Schema
// ---------------------------------------------------------------------------

fn default_true() -> bool {
    true
}

fn default_command() -> Vec<String> {
    vec!["/bin/sh".to_string(), "-c".to_string(), "true".to_string()]
}

#[derive(Debug, Deserialize)]
struct DumpRequest {
    backend: String,
    cwd: String,
    #[serde(default)]
    writable_roots: Vec<String>,
    #[serde(default)]
    unreadable_roots: Vec<String>,
    #[serde(default)]
    unreadable_globs: Vec<String>,
    #[serde(default)]
    read_only_subpaths: Vec<String>,
    #[serde(default)]
    readable_roots: Vec<String>,
    #[serde(default = "default_true")]
    has_full_disk_read_access: bool,
    #[serde(default)]
    include_platform_defaults: bool,
    #[serde(default)]
    network_access: bool,
    #[serde(default)]
    glob_scan_max_depth: Option<usize>,
    #[serde(default = "default_true")]
    mount_proc: bool,
    #[serde(default)]
    inherit_pid_namespace: bool,
    #[serde(default = "default_command")]
    command: Vec<String>,
}

#[derive(Debug, Serialize)]
struct DumpResponse {
    target: &'static str,
    backend: String,
    compiler_mode: &'static str,
    profile_text: String,
    params: BTreeMap<String, String>,
    bwrap_argv: Vec<String>,
    seatbelt_args: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    expanded_unreadable_globs: Option<Vec<String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    mount_plan: Option<serde_json::Value>,
}

fn read_input_json() -> Result<String> {
    let mut args = env::args().skip(1);
    let mut input_path: Option<PathBuf> = None;
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--input" | "-i" => {
                let path = args
                    .next()
                    .context("expected file path argument after --input")?;
                input_path = Some(PathBuf::from(path));
            }
            "--help" | "-h" => {
                println!(
                    "Usage: codex-dump [--input <request.json>]\n\
                     Reads a JSON policy request from stdin or --input and prints deterministic JSON to stdout."
                );
                std::process::exit(0);
            }
            other => bail!("unrecognized argument: {other}"),
        }
    }
    if let Some(path) = input_path {
        fs::read_to_string(&path)
            .with_context(|| format!("failed to read input file {}", path.display()))
    } else {
        let mut buf = String::new();
        io::stdin()
            .read_to_string(&mut buf)
            .context("failed to read JSON request from stdin")?;
        Ok(buf)
    }
}

fn build_codex_policy(
    req: &DumpRequest,
    cwd: &AbsolutePathBuf,
) -> Result<(FileSystemSandboxPolicy, NetworkSandboxPolicy)> {
    let mut entries: Vec<FileSystemSandboxEntry> = Vec::new();

    if req.has_full_disk_read_access {
        entries.push(FileSystemSandboxEntry::new(
            FileSystemPath::Special {
                value: FileSystemSpecialPath::Root,
            },
            FileSystemAccessMode::Read,
        ));
    } else {
        if req.include_platform_defaults {
            entries.push(FileSystemSandboxEntry::new(
                FileSystemPath::Special {
                    value: FileSystemSpecialPath::Minimal,
                },
                FileSystemAccessMode::Read,
            ));
        }
        for root in &req.readable_roots {
            let abs = AbsolutePathBuf::resolve_path_against_base(root, cwd.as_path());
            entries.push(FileSystemSandboxEntry::new(
                FileSystemPath::from(abs),
                FileSystemAccessMode::Read,
            ));
        }
    }

    for root in &req.writable_roots {
        let abs = AbsolutePathBuf::resolve_path_against_base(root, cwd.as_path());
        entries.push(FileSystemSandboxEntry::new(
            FileSystemPath::from(abs),
            FileSystemAccessMode::Write,
        ));
    }

    for subpath in &req.read_only_subpaths {
        let abs = AbsolutePathBuf::resolve_path_against_base(subpath, cwd.as_path());
        entries.push(FileSystemSandboxEntry::new(
            FileSystemPath::from(abs),
            FileSystemAccessMode::Read,
        ));
    }

    for denied in &req.unreadable_roots {
        let abs = AbsolutePathBuf::resolve_path_against_base(denied, cwd.as_path());
        entries.push(FileSystemSandboxEntry::new(
            FileSystemPath::from(abs),
            FileSystemAccessMode::Deny,
        ));
    }

    for pattern in &req.unreadable_globs {
        entries.push(FileSystemSandboxEntry::new(
            FileSystemPath::GlobPattern {
                pattern: pattern.clone(),
            },
            FileSystemAccessMode::Deny,
        ));
    }

    let mut policy = FileSystemSandboxPolicy::restricted(entries);
    policy.glob_scan_max_depth = req.glob_scan_max_depth;

    let network = if req.network_access {
        NetworkSandboxPolicy::Enabled
    } else {
        NetworkSandboxPolicy::Restricted
    };

    Ok((policy, network))
}

fn extract_seatbelt_profile_and_params(
    seatbelt_args: &[String],
) -> (String, BTreeMap<String, String>) {
    let mut profile_text = String::new();
    let mut params = BTreeMap::new();
    let mut idx = 0usize;
    while idx < seatbelt_args.len() {
        let tok = &seatbelt_args[idx];
        if tok == "--" {
            break;
        }
        if tok == "-p" && idx + 1 < seatbelt_args.len() {
            profile_text = seatbelt_args[idx + 1].clone();
            idx += 2;
            continue;
        }
        if let Some(rest) = tok.strip_prefix("-D")
            && let Some((key, val)) = rest.split_once('=')
        {
            params.insert(key.to_string(), val.to_string());
        }
        idx += 1;
    }
    (profile_text, params)
}

fn run_sbpl(
    req: &DumpRequest,
    policy: &FileSystemSandboxPolicy,
    network: NetworkSandboxPolicy,
    cwd: &AbsolutePathBuf,
) -> Result<DumpResponse> {
    #[cfg(target_os = "macos")]
    let (seatbelt_args, compiler_mode) = {
        let args = seatbelt::create_seatbelt_command_args_with_profile(
            seatbelt::CreateSeatbeltCommandArgsParams {
                command: req.command.clone(),
                file_system_sandbox_policy: policy,
                network_sandbox_policy: network,
                sandbox_policy_cwd: cwd.as_path(),
                enforce_managed_network: false,
                managed_network: None,
                extra_allow_unix_sockets: &[],
            },
            seatbelt::MacosSeatbeltProfile::Process,
            None,
        )
        .map_err(|err| anyhow::anyhow!("seatbelt preparation failed: {err}"))?;
        (args, "upstream_seatbelt_rs_macos")
    };

    #[cfg(not(target_os = "macos"))]
    let (seatbelt_args, compiler_mode) = {
        let args = seatbelt_cross::build_seatbelt_args(
            policy,
            network,
            cwd.as_path(),
            req.command.clone(),
        )?;
        (args, "upstream_codex_protocol_plus_sbpl_templates")
    };

    let (profile_text, params) = extract_seatbelt_profile_and_params(&seatbelt_args);
    Ok(DumpResponse {
        target: "codex",
        backend: "sbpl".to_string(),
        compiler_mode,
        profile_text,
        params,
        bwrap_argv: Vec::new(),
        seatbelt_args,
        expanded_unreadable_globs: None,
        mount_plan: None,
    })
}

fn run_bwrap(
    req: &DumpRequest,
    policy: &FileSystemSandboxPolicy,
    cwd: &AbsolutePathBuf,
) -> Result<DumpResponse> {
    #[cfg(target_os = "linux")]
    {
        let options = bwrap::BwrapOptions {
            register_targets: false,
            implicit_tmpdir_root: None,
            mount_proc: req.mount_proc,
            require_command_cwd: false,
            inherit_pid_namespace: req.inherit_pid_namespace,
            network_mode: if req.network_access {
                bwrap::BwrapNetworkMode::FullAccess
            } else {
                bwrap::BwrapNetworkMode::Isolated
            },
            file_overlay: None,
            reuse_fd_limit: None,
            mask_wsl_interop: false,
            mask_wslg_distro: false,
            glob_scan_max_depth: req.glob_scan_max_depth,
            expected_helper_mounts: None,
        };

        let raw_globs = policy.get_unreadable_globs_with_cwd(cwd.as_path());
        let mut expanded_globs: Vec<String> = bwrap::expand_unreadable_globs(
            &raw_globs,
            cwd.as_path(),
            req.glob_scan_max_depth.or(policy.glob_scan_max_depth),
        )
        .map_err(|err| anyhow::anyhow!("expand_unreadable_globs failed: {err}"))?
        .into_iter()
        .map(|p| p.to_string_lossy().into_owned())
        .collect();
        expanded_globs.sort();
        expanded_globs.dedup();

        let bwrap_args = bwrap::create_bwrap_command_args(
            req.command.clone(),
            policy,
            cwd.as_path(),
            cwd.as_path(),
            options,
        )
        .map_err(|err| anyhow::anyhow!("create_bwrap_command_args failed: {err}"))?;

        let mount_plan = serde_json::to_value(&bwrap_args.mounts)
            .context("failed to serialize upstream bwrap mount plan")?;
        let (rendered_argv, _preserved_fds) = bwrap_args
            .render_argv(/*fd_binds*/ true)
            .context("BwrapArgs::render_argv failed")?;
        let bwrap_argv: Vec<String> = rendered_argv
            .into_iter()
            .map(|tok| tok.to_string_lossy().into_owned())
            .collect();

        Ok(DumpResponse {
            target: "codex",
            backend: "bwrap".to_string(),
            compiler_mode: "upstream_linux_sandbox_bwrap_rs",
            profile_text: String::new(),
            params: BTreeMap::new(),
            bwrap_argv,
            seatbelt_args: Vec::new(),
            expanded_unreadable_globs: Some(expanded_globs),
            mount_plan: Some(mount_plan),
        })
    }

    #[cfg(not(target_os = "linux"))]
    {
        let _ = (req, policy, cwd);
        bail!("backend \"bwrap\" requires compiling and running codex-dump on Linux")
    }
}

fn main() -> Result<()> {
    let raw_input = read_input_json()?;
    let req: DumpRequest =
        serde_json::from_str(&raw_input).context("failed to parse JSON DumpRequest")?;
    let cwd = AbsolutePathBuf::from_absolute_path_checked(Path::new(&req.cwd))
        .with_context(|| format!("invalid absolute cwd: {}", req.cwd))?;
    let (policy, network) = build_codex_policy(&req, &cwd)?;

    let response = match req.backend.as_str() {
        "sbpl" => run_sbpl(&req, &policy, network, &cwd)?,
        "bwrap" => run_bwrap(&req, &policy, &cwd)?,
        other => bail!("unsupported backend {other:?} (expected \"sbpl\" or \"bwrap\")"),
    };

    let output = serde_json::to_string_pretty(&response)?;
    println!("{output}");
    Ok(())
}
