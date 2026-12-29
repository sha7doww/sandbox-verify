"""Policy compiler extractors and parsers for macOS Seatbelt, Linux bwrap, and Landlock."""

from sandbox_verify.extractors.ast_types import (
    AccessFs,
    BwrapFlags,
    BwrapMountOp,
    ExtractedLandlockProfile,
    LandlockRule,
    LandlockSkippedPath,
    ParsedBwrapProfile,
    ParsedSBPLProfile,
    SBPLFilter,
    SBPLModifier,
    SBPLRule,
    SourceProvenance,
    TargetExtractionResult,
)
from sandbox_verify.extractors.bwrap_parser import (
    BwrapParseError,
    parse_bwrap_argv,
    parse_bwrap_shell_command,
)
from sandbox_verify.extractors.codex import (
    CodexPolicyConfig,
    CodexWritableRootConfig,
    build_seatbelt_unreadable_glob_policy,
    extract_codex_linux,
    extract_codex_macos,
    seatbelt_regex_for_glob,
)
from sandbox_verify.extractors.gemini_cli import (
    GeminiCLIConfig,
    extract_gemini_cli_linux,
    extract_gemini_cli_macos,
)
from sandbox_verify.extractors.landlock_extractor import (
    compile_capability_free_baseline,
    compile_landlock_policy,
    normalize_policy_path,
    tailor_access_for_target,
)
from sandbox_verify.extractors.openshell import (
    OpenShellPolicyConfig,
    extract_openshell_baseline,
    extract_openshell_landlock,
    parse_openshell_policy_yaml,
)
from sandbox_verify.extractors.sandbox_runtime import (
    SandboxRuntimeConfig,
    extract_sandbox_runtime_linux,
    extract_sandbox_runtime_macos,
)
from sandbox_verify.extractors.sbpl_parser import (
    SBPLParseError,
    parse_sbpl,
    parse_sbpl_file,
    parse_sexprs,
    tokenize_sbpl,
)

__all__ = [
    # AST types
    "AccessFs",
    "BwrapFlags",
    "BwrapMountOp",
    "ExtractedLandlockProfile",
    "LandlockRule",
    "LandlockSkippedPath",
    "ParsedBwrapProfile",
    "ParsedSBPLProfile",
    "SBPLFilter",
    "SBPLModifier",
    "SBPLRule",
    "SourceProvenance",
    "TargetExtractionResult",
    # Parsers
    "BwrapParseError",
    "SBPLParseError",
    "parse_bwrap_argv",
    "parse_bwrap_shell_command",
    "parse_sbpl",
    "parse_sbpl_file",
    "parse_sexprs",
    "tokenize_sbpl",
    # Landlock compiler primitives
    "compile_capability_free_baseline",
    "compile_landlock_policy",
    "normalize_policy_path",
    "tailor_access_for_target",
    # Target extractors
    "CodexPolicyConfig",
    "CodexWritableRootConfig",
    "GeminiCLIConfig",
    "OpenShellPolicyConfig",
    "SandboxRuntimeConfig",
    "build_seatbelt_unreadable_glob_policy",
    "extract_codex_linux",
    "extract_codex_macos",
    "extract_gemini_cli_linux",
    "extract_gemini_cli_macos",
    "extract_openshell_baseline",
    "extract_openshell_landlock",
    "extract_sandbox_runtime_linux",
    "extract_sandbox_runtime_macos",
    "parse_openshell_policy_yaml",
    "seatbelt_regex_for_glob",
]
