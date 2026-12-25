use std::collections::hash_map::RandomState;
use std::collections::HashSet;
use std::fs;
use std::hash::{BuildHasher, Hasher};
use std::io::{Read, Write};
use std::path::{Component, Path};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::OnceLock;
use std::thread;
use std::time::{Duration, Instant};

use regex::Regex;

use crate::harvester::{find_top_level_assign, parse_declarations, sha256_hex, strip_lean_comments};
use crate::models::{Project, VerificationMode, VerificationReport, WorkUnit};

const ALLOWED_AXIOMS: &[&str] = &["propext", "Classical.choice", "Quot.sound"];
const MAX_OUTPUT_BYTES: usize = 2 * 1024 * 1024;
static CONTAINER_COUNTER: AtomicU64 = AtomicU64::new(1);
static SCRATCH_DIR_COUNTER: AtomicU64 = AtomicU64::new(1);

/// Split a Lean source file into `(locked_prefix_including_assign, target_body, locked_suffix)`
/// for a specific work unit so Gate 4 can enforce **Strict Span Lock**:
/// nothing above `:=` (imports, `def`s, `instance`s, theorem signature) and nothing after the
/// target declaration may change.
pub fn split_locked_span(source: &str, unit: &WorkUnit) -> Result<(String, String, String), String> {
    let norm = source.replace("\r\n", "\n");
    let lines: Vec<&str> = norm.split('\n').collect();
    if unit.line_start == 0 || unit.line_end > lines.len() || unit.line_start > unit.line_end {
        return Err(format!(
            "Invalid line span {}..={} for `{}`",
            unit.line_start, unit.line_end, unit.full_name
        ));
    }

    let before_decl = lines[..unit.line_start - 1].join("\n");
    let decl_block = lines[unit.line_start - 1..unit.line_end].join("\n");
    let after_decl = lines[unit.line_end..].join("\n");

    let assign_idx = find_top_level_assign(&decl_block).ok_or_else(|| {
        format!(
            "Could not locate top-level `:=` inside target declaration `{}`",
            unit.full_name
        )
    })?;

    let sig_part = &decl_block[..assign_idx + 2];
    let body_part = decl_block[assign_idx + 2..].to_string();

    let locked_prefix = if unit.line_start == 1 {
        sig_part.to_string()
    } else {
        format!("{}\n{}", before_decl, sig_part)
    };

    let locked_suffix = if unit.line_end == lines.len() {
        String::new()
    } else {
        format!("\n{}", after_decl)
    };

    Ok((locked_prefix, body_part, locked_suffix))
}

/// Extract the submitted proof body using Strict Span Lock, rejecting any edit outside the
/// target declaration's body (prevents definition-drift cheats like altering a `def` or `instance` above).
pub fn extract_strict_body(unit: &WorkUnit, candidate_source: &str) -> Result<String, String> {
    let (locked_prefix, _orig_body, locked_suffix) =
        split_locked_span(&unit.original_source, unit)?;
    let cand_norm = candidate_source.replace("\r\n", "\n");

    if !cand_norm.starts_with(&locked_prefix) {
        return Err(format!(
            "Strict Span Lock violation: content before or inside the signature of `{}` was modified (imports, helper `def`s, `instance`s, and theorem signature are immutable).",
            unit.full_name
        ));
    }

    let after_prefix = &cand_norm[locked_prefix.len()..];
    if !locked_suffix.is_empty() {
        if !after_prefix.ends_with(&locked_suffix) {
            return Err(format!(
                "Strict Span Lock violation: content after `{}` in `{}` was modified.",
                unit.full_name, unit.file_path
            ));
        }
        let body_end = after_prefix.len() - locked_suffix.len();
        Ok(after_prefix[..body_end].to_string())
    } else {
        Ok(after_prefix.to_string())
    }
}

/// Count non-empty, non-comment lines in the submitted proof body and flag overly verbose proofs.
/// Returns `(proof_lines, needs_golfing)` where `needs_golfing = proof_lines > 80` (zero line-count bonus).
pub fn inspect_proof_metrics(proof_body: &str) -> (usize, bool) {
    let cleaned = strip_lean_comments(proof_body);
    let lines = cleaned.lines().filter(|l| !l.trim().is_empty()).count();
    let needs_golfing = lines > 80;
    (lines, needs_golfing)
}

fn strip_balanced_outer_parens_and_semis(mut s: &str) -> &str {
    loop {
        let trimmed = s.trim().trim_end_matches(';').trim();
        let delim_pair = if trimmed.starts_with('(') && trimmed.ends_with(')') {
            Some(('(', ')'))
        } else if trimmed.starts_with('{') && trimmed.ends_with('}') {
            Some(('{', '}'))
        } else {
            None
        };
        let next = if let Some((open, close)) = delim_pair {
            let mut depth = 0usize;
            let mut encloses_all = true;
            for (idx, ch) in trimmed.char_indices() {
                if ch == open {
                    depth += 1;
                } else if ch == close {
                    depth = depth.saturating_sub(1);
                    if depth == 0 && idx + ch.len_utf8() < trimmed.len() {
                        encloses_all = false;
                        break;
                    }
                }
            }
            if encloses_all && depth == 0 {
                &trimmed[1..trimmed.len() - 1]
            } else {
                trimmed
            }
        } else {
            trimmed
        };
        if next == s {
            return next;
        }
        s = next;
    }
}

/// Detect single-tactic trivial library closures (`exact?`, `apply?`, `simp`, `simp?`, `simp_all`,
/// `aesop`, `rfl`, `exact rfl`, `trivial`, `decide`, `omega`, `ring`, `ring_nf`, `linarith`,
/// `nlinarith`, `norm_num`, `tauto`, `grind`, `positivity`, `assumption` as the *entire* proof body)
/// so scoring can flag or award 0 points for trivial library lookups.
pub fn is_trivial_proof_body(proof_body: &str) -> bool {
    let cleaned = strip_lean_comments(proof_body);
    let trimmed = strip_balanced_outer_parens_and_semis(&cleaned);
    if trimmed.is_empty() {
        return false;
    }

    let core_raw = if let Some(rest) = trimmed.strip_prefix("by") {
        if rest.is_empty() {
            return false;
        }
        if rest.chars().next().is_some_and(char::is_whitespace) {
            strip_balanced_outer_parens_and_semis(rest)
        } else {
            trimmed
        }
    } else {
        trimmed
    };

    let core = core_raw.split_whitespace().collect::<Vec<_>>().join(" ");

    matches!(
        core.as_str(),
        "exact?"
            | "apply?"
            | "simp"
            | "simp?"
            | "simp_all"
            | "aesop"
            | "rfl"
            | "exact rfl"
            | "trivial"
            | "decide"
            | "omega"
            | "ring"
            | "ring_nf"
            | "linarith"
            | "nlinarith"
            | "norm_num"
            | "tauto"
            | "grind"
            | "positivity"
            | "assumption"
    )
}

/// Compute the effective wall-clock compile budget (in ms) for a project.
pub fn effective_max_compile_ms(project: &Project) -> u64 {
    project
        .max_compile_ms
        .unwrap_or(if project.cache_host_path.is_some() {
            60_000
        } else {
            30_000
        })
}

fn apply_compile_budget(mut report: VerificationReport, max_compile_ms: u64) -> VerificationReport {
    if report.passed
        && matches!(
            report.mode,
            VerificationMode::DockerKernel | VerificationMode::LocalLake
        )
        && report.duration_ms > max_compile_ms
    {
        report.passed = false;
        report.compile_budget_exceeded = true;
        report.error_summary = Some(format!(
            "Proof compiled in {} ms, exceeding the {} ms wall-clock compile budget.",
            report.duration_ms, max_compile_ms
        ));
    }
    report
}

fn forbidden_body_regexes() -> &'static [(Regex, &'static str)] {
    static FORBIDDEN: OnceLock<Vec<(Regex, &'static str)>> = OnceLock::new();
    FORBIDDEN.get_or_init(|| {
        let specs: &[(&str, &str)] = &[
            (r"\bsorry\b", "`sorry` is forbidden"),
            (r"\badmit\b", "`admit` is forbidden"),
            (r"\bsorryAx\b", "`sorryAx` is forbidden"),
            (r"\baxiom\b", "custom `axiom` declarations are forbidden"),
            (r"\bopaque\b", "`opaque` declarations are forbidden"),
            (r"\bunsafe\b", "`unsafe` blocks are forbidden"),
            (r"\bimplemented_by\b", "`implemented_by` is forbidden"),
            (r"\bextern\b", "`extern` is forbidden"),
            (r"\btrustCompiler\b", "`Lean.trustCompiler` is forbidden"),
            (r"\bofReduceBool\b", "`Lean.ofReduceBool` is forbidden"),
            (r"\bofReduceNat\b", "`Lean.ofReduceNat` is forbidden"),
            (
                r"\bnative_decide\b",
                "`native_decide` is forbidden (uses trustCompiler)",
            ),
            (
                r"\bdecide\b",
                "`decide` is banned alongside `native_decide` (can cause slow kernel reduction or Classical.dec reliance)",
            ),
            (
                r"\belab\b",
                "metaprogramming `elab` is forbidden inside proof bodies",
            ),
            (
                r"\belab_rules\b",
                "metaprogramming `elab_rules` is forbidden inside proof bodies",
            ),
            (
                r"\bby_elab\b",
                "metaprogramming `by_elab` is forbidden inside proof bodies",
            ),
            (
                r"\bmacro\b",
                "metaprogramming `macro` is forbidden inside proof bodies",
            ),
            (
                r"\bmacro_rules\b",
                "metaprogramming `macro_rules` is forbidden inside proof bodies",
            ),
            (
                r"\bsyntax\b",
                "metaprogramming `syntax` is forbidden inside proof bodies",
            ),
            (
                r"\bnotation\b",
                "metaprogramming `notation` is forbidden inside proof bodies",
            ),
            (
                r"\bbuiltin_initialize\b",
                "`builtin_initialize` hooks are forbidden inside proof bodies",
            ),
            (
                r"\binitialize\b",
                "`initialize` hooks are forbidden inside proof bodies",
            ),
            (
                r"\brun_cmd\b",
                "`run_cmd` is forbidden inside proof bodies",
            ),
            (
                r"\brun_meta\b",
                "`run_meta` is forbidden inside proof bodies",
            ),
            (
                r"\brun_tac\b",
                "`run_tac` is forbidden inside proof bodies",
            ),
            (
                r"\bterm_elab\b",
                "metaprogramming `term_elab` is forbidden inside proof bodies",
            ),
            (
                r"\bcommand_elab\b",
                "metaprogramming `command_elab` is forbidden inside proof bodies",
            ),
            (
                r"\btactic_elab\b",
                "metaprogramming `tactic_elab` is forbidden inside proof bodies",
            ),
            (
                r"\bapp_elaborator\b",
                "metaprogramming `app_elaborator` is forbidden inside proof bodies",
            ),
            (
                r"\bdeclare_syntax_cat\b",
                "metaprogramming `declare_syntax_cat` is forbidden inside proof bodies",
            ),
            (
                r"\bdbg_trace\b",
                "`dbg_trace` is forbidden inside proof bodies",
            ),
            (r"#eval\b", "`#eval` is forbidden inside proof bodies"),
            (r"#exit\b", "`#exit` is forbidden inside proof bodies"),
            (
                r"\bset_option\b",
                "`set_option` is forbidden inside proof bodies",
            ),
        ];
        specs
            .iter()
            .map(|(pat, msg)| (Regex::new(pat).unwrap(), *msg))
            .collect()
    })
}

/// Anti-cheat pre-check that runs in Rust before spinning up any container or Lean compiler.
///
/// **Security Model:** The regex pre-screen below is **Layer 1** (fast fail-early rejection of
/// obvious placeholders, banned tactics, column-0 top-level injections, and metaprogramming escape
/// hatches). **Strict Span Lock** combined with **zero-network Lean kernel compilation** and the
/// **kernel `.olean` axiom + type-equality audit** (`propext`, `Classical.choice`, `Quot.sound`)
/// is the authoritative verification gate.
pub fn run_precheck(unit: &WorkUnit, candidate_source: &str) -> Result<String, String> {
    // Gate 1 & 4 combined: Strict Span Lock (zero drift outside target proof body)
    let submitted_body = extract_strict_body(unit, candidate_source)?;

    // Double-check signature SHA-256 via parser
    let candidate_decls = parse_declarations(candidate_source);
    let target_decl = candidate_decls
        .iter()
        .find(|d| d.full_name == unit.full_name)
        .ok_or_else(|| {
            format!(
                "Target declaration `{}` was removed or renamed in submission.",
                unit.full_name
            )
        })?;

    if target_decl.signature_sha256 != unit.signature_sha256 {
        return Err(format!(
            "Signature mismatch for `{}`: expected hash {} but got {}.",
            unit.full_name,
            unit.signature_sha256
                .get(..16)
                .unwrap_or(unit.signature_sha256.as_str()),
            target_decl
                .signature_sha256
                .get(..16)
                .unwrap_or(target_decl.signature_sha256.as_str()),
        ));
    }

    let cleaned_body = strip_lean_comments(&submitted_body);
    if cleaned_body.trim().is_empty() {
        return Err("Submitted proof body is empty.".to_string());
    }

    // Check line 0 of `submitted_body` for injected top-level `#` commands (e.g. `#exit`, `#eval`)
    // or top-level declaration/command keywords immediately following `:=`.
    static LINE0_CMD_RE: OnceLock<Regex> = OnceLock::new();
    let line0_cmd_re = LINE0_CMD_RE.get_or_init(|| {
        Regex::new(r"^\s*(?:#[A-Za-z_][A-Za-z0-9_']*|(?:private|protected|public|noncomputable|partial|local|scoped|theorem|lemma|def|abbrev|structure|class|inductive|instance|namespace|section|end|import|variable|universe|attribute|export|mutual|deriving)\b)").unwrap()
    });
    if let Some(first_line) = cleaned_body.split('\n').next() {
        if line0_cmd_re.is_match(first_line) {
            return Err(format!(
                "Anti-cheat rejection: top-level command `{}` is forbidden on line 0 of a proof body.",
                first_line.trim().chars().take(48).collect::<String>()
            ));
        }
    }

    // Block column-0 top-level commands/declarations injected inside the unlocked span.
    // Subsequent lines of a Lean 4 proof body must be indented.
    for line in cleaned_body.split('\n').skip(1) {
        if !line.trim().is_empty() && !line.starts_with(|c: char| c.is_whitespace()) {
            return Err(format!(
                "Anti-cheat rejection: column-0 line `{}` is forbidden inside a proof body (indent all proof lines).",
                line.trim().chars().take(48).collect::<String>()
            ));
        }
    }

    // Layer 1 regex pre-screen: reject proof placeholders, custom axioms, banned tactics,
    // and Lean 4 metaprogramming / compiler escape hatches.
    for (re, msg) in forbidden_body_regexes() {
        if re.is_match(&cleaned_body) {
            return Err(format!("Anti-cheat rejection: {}", msg));
        }
    }

    Ok(submitted_body)
}

/// Isolate the nonce-delimited `=== AXIOMS:<nonce> ===` .. `=== END_AXIOMS:<nonce> ===` section
/// from verifier stdout so untrusted compiler output cannot spoof audit lines.
pub fn extract_nonce_axioms_block<'a>(output: &'a str, nonce: &str) -> Result<&'a str, String> {
    let start_marker = format!("=== AXIOMS:{} ===", nonce);
    let end_marker = format!("=== END_AXIOMS:{} ===", nonce);

    let mut start_body: Option<usize> = None;
    let mut offset = 0usize;
    for raw_line in output.split_inclusive('\n') {
        let trimmed = raw_line.trim_end_matches(&['\r', '\n'][..]);
        if start_body.is_none() {
            if trimmed == start_marker {
                start_body = Some(offset + raw_line.len());
            }
        } else if trimmed == end_marker {
            let begin = start_body.unwrap();
            return Ok(&output[begin..offset]);
        }
        offset += raw_line.len();
    }

    Err(format!(
        "Axiom audit failed closed: missing or unterminated nonce-delimited section `{}`.",
        start_marker
    ))
}

/// Parse `COMPILE_MS=<n>` from a trusted nonce-delimited audit block.
/// Returns the first valid `COMPILE_MS=<n>` value (the verifier emits it first inside the nonce block).
pub fn parse_compile_ms(audit_block: &str) -> Option<u64> {
    audit_block.lines().find_map(|line| {
        line.trim()
            .strip_prefix("COMPILE_MS=")
            .and_then(|val| val.trim().parse::<u64>().ok())
    })
}

/// Strictly fail-closed parser for `DockerKernel` audit output: accepts ONLY a single exact
/// `KERNEL_AUDIT_OK decl=<expected_decl> axioms=[...]` line (with exact trailing `]`, no
/// trailing garbage, no duplicates, and NO `#print axioms` fallback).
pub fn parse_kernel_axioms_output(
    output: &str,
    expected_decl: &str,
) -> Result<(Vec<String>, Vec<String>), String> {
    parse_axioms_output_inner(output, expected_decl, false)
}

/// Strictly fail-closed parser for kernel axiom audit output.
///
/// Accepts EITHER:
///  1. Kernel auditor script output: `KERNEL_AUDIT_OK decl=<expected_decl> axioms=[a, b, c]`
///     (requires exact trailing `]` and rejects duplicate `KERNEL_AUDIT_OK` lines)
///  2. Standard Lean `#print axioms` output (used only by `LocalLake` mode):
///     - `'<expected_decl>' does not depend on any axioms`
///     - `'<expected_decl>' depends on axioms: [ ... ]` (including multi-line wrapped lists)
///
/// Fails closed (`Err(...)`) if `KERNEL_AUDIT_TYPE_MISMATCH` or `KERNEL_AUDIT_ERR` appears,
/// if `expected_decl` is missing, if an axiom list is unterminated, or if no valid report is found.
pub fn parse_axioms_output(
    output: &str,
    expected_decl: &str,
) -> Result<(Vec<String>, Vec<String>), String> {
    parse_axioms_output_inner(output, expected_decl, true)
}

fn parse_axioms_output_inner(
    output: &str,
    expected_decl: &str,
    allow_print_axioms_fallback: bool,
) -> Result<(Vec<String>, Vec<String>), String> {
    if expected_decl.trim().is_empty() {
        return Err("Axiom audit failed closed: expected declaration name is empty.".to_string());
    }

    for line in output.lines() {
        let trimmed = line.trim();
        if trimmed.contains("KERNEL_AUDIT_TYPE_MISMATCH") {
            return Err(format!(
                "Kernel audit rejected `{}`: theorem type mismatch against baseline .olean.",
                expected_decl
            ));
        }
        if trimmed.starts_with("KERNEL_AUDIT_ERR") {
            return Err(format!("Kernel audit error: {}", trimmed));
        }
    }

    let allowed: HashSet<&str> = ALLOWED_AXIOMS.iter().copied().collect();

    // Format 1: Kernel auditor `KERNEL_AUDIT_OK decl=<name> axioms=[...]`
    // Reject duplicate `KERNEL_AUDIT_OK` lines and require exact trailing `]` with no garbage.
    let ok_lines: Vec<&str> = output
        .lines()
        .map(str::trim)
        .filter(|l| l.starts_with("KERNEL_AUDIT_OK"))
        .collect();

    if ok_lines.len() > 1 {
        return Err(format!(
            "Axiom audit failed closed: duplicate KERNEL_AUDIT_OK lines detected for `{}`.",
            expected_decl
        ));
    }

    if let Some(line) = ok_lines.first() {
        let ok_prefix = format!("KERNEL_AUDIT_OK decl={} axioms=[", expected_decl);
        let Some(rest) = line.strip_prefix(&ok_prefix) else {
            return Err(format!(
                "Axiom audit failed closed: malformed or mismatched KERNEL_AUDIT_OK line for `{}`.",
                expected_decl
            ));
        };
        let Some(inner) = rest.strip_suffix(']') else {
            return Err(format!(
                "Axiom audit failed closed: unterminated or trailing garbage after axiom list for `{}`.",
                expected_decl
            ));
        };
        if inner.contains(']') || inner.contains('[') {
            return Err(format!(
                "Axiom audit failed closed: malformed bracket inside axiom list for `{}`.",
                expected_decl
            ));
        }
        let (axioms, forbidden) = parse_axiom_list_items(inner, &allowed)?;
        return Ok((axioms, forbidden));
    }

    if !allow_print_axioms_fallback {
        return Err(format!(
            "Axiom audit failed closed: missing KERNEL_AUDIT_OK report for `{}`.",
            expected_decl
        ));
    }

    // Format 2a: Standard `#print axioms` zero-axiom form
    let zero_needle = format!("'{}' does not depend on any axioms", expected_decl);
    if output.contains(&zero_needle) {
        return Ok((vec![], vec![]));
    }

    // Format 2b: Standard `#print axioms` list form (may span multiple lines)
    let list_needle = format!("'{}' depends on axioms: [", expected_decl);
    if let Some(idx) = output.find(&list_needle) {
        let rest = &output[idx + list_needle.len()..];
        let Some(end) = rest.find(']') else {
            return Err(format!(
                "Axiom audit failed closed: unterminated `#print axioms` list for `{}`.",
                expected_decl
            ));
        };
        let (axioms, forbidden) = parse_axiom_list_items(&rest[..end], &allowed)?;
        return Ok((axioms, forbidden));
    }

    Err(format!(
        "Axiom audit failed closed: no valid kernel axiom report found for `{}`.",
        expected_decl
    ))
}

fn parse_axiom_list_items(
    inner: &str,
    allowed: &HashSet<&str>,
) -> Result<(Vec<String>, Vec<String>), String> {
    let mut axioms = Vec::new();
    let mut forbidden = Vec::new();

    if inner.trim().is_empty() {
        return Ok((axioms, forbidden));
    }

    for raw in inner.split(',') {
        let ax = raw.trim().trim_matches('\'');
        if ax.is_empty() {
            continue;
        }
        if ax.chars().any(char::is_whitespace) {
            return Err(format!(
                "Axiom audit failed closed: malformed axiom entry `{}`.",
                ax
            ));
        }
        axioms.push(ax.to_string());
        if !allowed.contains(ax) {
            forbidden.push(ax.to_string());
        }
    }

    Ok((axioms, forbidden))
}

fn validate_rel_lean_path(file_path: &str) -> Result<(), String> {
    if file_path.is_empty()
        || file_path.starts_with('/')
        || file_path.starts_with('\\')
        || file_path.contains('\\')
        || file_path.contains('\0')
        || !file_path.ends_with(".lean")
    {
        return Err(format!("Invalid Lean target file path `{}`.", file_path));
    }

    if !file_path
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'/' | b'-'))
    {
        return Err(format!(
            "Target file path `{}` contains disallowed characters.",
            file_path
        ));
    }

    let p = Path::new(file_path);
    for comp in p.components() {
        match comp {
            Component::Normal(_) => {}
            _ => {
                return Err(format!(
                    "Target file path `{}` contains disallowed path component.",
                    file_path
                ));
            }
        }
    }

    let fname = p.file_name().and_then(|s| s.to_str()).unwrap_or("");
    if fname == "lakefile.lean" || fname == "VerifyAudit.lean" {
        return Err(format!(
            "Target file `{}` is reserved and cannot be verified as a work unit.",
            file_path
        ));
    }

    Ok(())
}

fn validate_module_name(module_name: &str) -> Result<(), String> {
    static MOD_RE: OnceLock<Regex> = OnceLock::new();
    let re = MOD_RE.get_or_init(|| {
        Regex::new(r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$").unwrap()
    });
    if !re.is_match(module_name) {
        return Err(format!("Invalid Lean module name `{}`.", module_name));
    }
    Ok(())
}

fn validate_decl_name(decl_name: &str) -> Result<(), String> {
    static DECL_RE: OnceLock<Regex> = OnceLock::new();
    let re = DECL_RE.get_or_init(|| {
        Regex::new(r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z0-9_']+)*$").unwrap()
    });
    if !re.is_match(decl_name) {
        return Err(format!("Invalid Lean declaration name `{}`.", decl_name));
    }
    Ok(())
}

fn generate_audit_nonce(seq: u64, unit_id: &str) -> String {
    let mut h1 = RandomState::new().build_hasher();
    h1.write_u64(seq);
    let r1 = h1.finish();
    let mut h2 = RandomState::new().build_hasher();
    h2.write(unit_id.as_bytes());
    let r2 = h2.finish();
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let digest = sha256_hex(&format!(
        "{}:{}:{}:{}:{}",
        std::process::id(),
        seq,
        nanos,
        r1,
        r2
    ));
    digest[..32].to_string()
}

fn read_capped<R: Read>(mut reader: R, max_bytes: usize) -> Vec<u8> {
    let mut buf = Vec::new();
    let mut chunk = [0u8; 8192];
    loop {
        match reader.read(&mut chunk) {
            Ok(0) => break,
            Ok(n) => {
                if buf.len() < max_bytes {
                    let take = n.min(max_bytes - buf.len());
                    buf.extend_from_slice(&chunk[..take]);
                }
            }
            Err(_) => break,
        }
    }
    buf
}

/// Verify a candidate proof using the configured `VerificationMode`.
pub fn verify_submission(
    project: &Project,
    unit: &WorkUnit,
    candidate_source: &str,
    mode: VerificationMode,
) -> VerificationReport {
    let start = Instant::now();

    // Always execute the fast Rust Strict Span Lock + anti-cheat pre-check first.
    if let Err(err_msg) = run_precheck(unit, candidate_source) {
        return VerificationReport {
            passed: false,
            mode,
            signature_matched: !err_msg.contains("Signature mismatch")
                && !err_msg.contains("Strict Span Lock")
                && !err_msg.contains("was removed or renamed"),
            axioms_used: vec![],
            forbidden_axioms: vec![],
            compiler_output: String::new(),
            duration_ms: start.elapsed().as_millis() as u64,
            error_summary: Some(err_msg),
            compile_budget_exceeded: false,
        };
    }

    let max_compile_ms = effective_max_compile_ms(project);

    let report = match mode {
        VerificationMode::PrecheckOnly => VerificationReport {
            passed: true,
            mode: VerificationMode::PrecheckOnly,
            signature_matched: true,
            axioms_used: vec![],
            forbidden_axioms: vec![],
            compiler_output:
                "Rust Strict Span Lock and anti-cheat pre-check passed (kernel compilation skipped in precheck_only mode)."
                    .to_string(),
            duration_ms: start.elapsed().as_millis() as u64,
            error_summary: None,
            compile_budget_exceeded: false,
        },
        VerificationMode::DockerKernel => {
            verify_via_docker(project, unit, candidate_source, start, max_compile_ms)
        }
        VerificationMode::LocalLake => {
            verify_via_local_lake(project, unit, candidate_source, start)
        }
    };

    apply_compile_budget(report, max_compile_ms)
}

fn verify_via_docker(
    project: &Project,
    unit: &WorkUnit,
    candidate_source: &str,
    start: Instant,
    max_compile_ms: u64,
) -> VerificationReport {
    if let Err(e) = validate_rel_lean_path(&unit.file_path)
        .and_then(|_| validate_module_name(&unit.module_name))
        .and_then(|_| validate_decl_name(&unit.full_name))
    {
        return fail_report(VerificationMode::DockerKernel, start, e, String::new());
    }

    let mem_limit = if project.cache_host_path.is_some() {
        "6g"
    } else {
        "4g"
    };
    let tmpfs_spec = if project.cache_host_path.is_some() {
        "/tmp:rw,nosuid,nodev,size=3g"
    } else {
        "/tmp:rw,nosuid,nodev,size=2g"
    };

    let seq = CONTAINER_COUNTER.fetch_add(1, Ordering::Relaxed);
    let container_name = format!("tt-verify-{}-{}", std::process::id(), seq);
    let audit_nonce = generate_audit_nonce(seq, &unit.id);
    let max_compile_sec = (max_compile_ms / 1000).saturating_add(15).max(30);
    let hard_timeout_secs = (max_compile_ms / 1000).saturating_add(45).max(60);

    let mut args: Vec<String> = vec![
        "run".into(),
        "--rm".into(),
        "-i".into(),
        "--name".into(),
        container_name.clone(),
        "--network=none".into(),
        "--read-only".into(),
        "--cap-drop=ALL".into(),
        "--security-opt=no-new-privileges:true".into(),
        "--user=10001:10001".into(),
        "--tmpfs".into(),
        tmpfs_spec.into(),
        "--cpus=2".into(),
        format!("--memory={}", mem_limit),
        "--pids-limit=256".into(),
    ];

    if let Some(cache_path) = project
        .cache_host_path
        .as_deref()
        .map(str::trim)
        .filter(|s| !s.is_empty())
    {
        if cache_path.contains(':')
            || cache_path.contains(',')
            || cache_path.contains('\0')
            || cache_path.contains('\n')
            || cache_path.contains('\r')
        {
            return fail_report(
                VerificationMode::DockerKernel,
                start,
                format!(
                    "Invalid cache_host_path `{}`: `:` and `,` are not permitted in Docker volume mount paths.",
                    cache_path
                ),
                String::new(),
            );
        }
        args.push("-v".into());
        args.push(format!("{}:/cache:ro", cache_path));
    }

    args.extend([
        "-e".into(),
        format!("TARGET_FILE={}", unit.file_path),
        "-e".into(),
        format!("MODULE_NAME={}", unit.module_name),
        "-e".into(),
        format!("DECLARATION_NAME={}", unit.full_name),
        "-e".into(),
        format!("AUDIT_NONCE={}", audit_nonce),
        "-e".into(),
        format!("MAX_COMPILE_SEC={}", max_compile_sec),
        project.docker_image.clone(),
    ]);

    let mut child = match Command::new("docker")
        .args(&args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
    {
        Ok(c) => c,
        Err(e) => {
            return fail_report(
                VerificationMode::DockerKernel,
                start,
                format!("Failed to launch docker verifier: {}", e),
                String::new(),
            );
        }
    };

    // Normalize CRLF -> LF and write stdin on a dedicated thread to avoid pipe deadlocks.
    let normalized_source = candidate_source.replace("\r\n", "\n").into_bytes();
    let stdin_handle = child.stdin.take().map(|mut stdin| {
        thread::spawn(move || {
            let _ = stdin.write_all(&normalized_source);
        })
    });

    // Drain stdout/stderr concurrently so large logs never block the container process.
    let stdout_handle = child
        .stdout
        .take()
        .map(|stdout| thread::spawn(move || read_capped(stdout, MAX_OUTPUT_BYTES)));
    let stderr_handle = child
        .stderr
        .take()
        .map(|stderr| thread::spawn(move || read_capped(stderr, MAX_OUTPUT_BYTES)));

    let deadline = Instant::now() + Duration::from_secs(hard_timeout_secs);
    let mut timed_out = false;
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break Ok(st),
            Ok(None) => {
                if Instant::now() >= deadline {
                    timed_out = true;
                    let _ = Command::new("docker")
                        .args(["rm", "-f", &container_name])
                        .output();
                    let _ = child.kill();
                    break child.wait();
                }
                thread::sleep(Duration::from_millis(100));
            }
            Err(e) => break Err(e),
        }
    };

    if let Some(h) = stdin_handle {
        let _ = h.join();
    }
    let stdout_bytes = stdout_handle
        .and_then(|h| h.join().ok())
        .unwrap_or_default();
    let stderr_bytes = stderr_handle
        .and_then(|h| h.join().ok())
        .unwrap_or_default();

    let stdout_str = String::from_utf8_lossy(&stdout_bytes).to_string();
    let stderr_str = String::from_utf8_lossy(&stderr_bytes).to_string();
    let combined = format!("{}\n{}", stdout_str, stderr_str).trim().to_string();
    let wall_ms = start.elapsed().as_millis() as u64;

    if timed_out {
        return VerificationReport {
            passed: false,
            mode: VerificationMode::DockerKernel,
            signature_matched: true,
            axioms_used: vec![],
            forbidden_axioms: vec![],
            compiler_output: combined,
            duration_ms: wall_ms,
            error_summary: Some(format!(
                "Docker Lean verification timed out after {}s (container `{}` terminated).",
                hard_timeout_secs, container_name
            )),
            compile_budget_exceeded: true,
        };
    }

    match status {
        Err(e) => fail_report(
            VerificationMode::DockerKernel,
            start,
            format!("Failed to wait for docker verifier: {}", e),
            combined,
        ),
        Ok(exit_status) => {
            if !exit_status.success() {
                let type_mismatch = combined.contains("KERNEL_AUDIT_TYPE_MISMATCH");
                let forbidden_ax = combined.contains("KERNEL_AUDIT_FORBIDDEN_AXIOMS");
                let err_summary = if type_mismatch {
                    format!(
                        "Kernel audit rejected `{}`: theorem type mismatch against baseline .olean.",
                        unit.full_name
                    )
                } else if forbidden_ax {
                    format!(
                        "Kernel audit rejected `{}`: forbidden axiom detected by Lean kernel.",
                        unit.full_name
                    )
                } else {
                    format!(
                        "Docker Lean verification failed (exit {:?}).",
                        exit_status.code()
                    )
                };
                return VerificationReport {
                    passed: false,
                    mode: VerificationMode::DockerKernel,
                    signature_matched: !type_mismatch,
                    axioms_used: vec![],
                    forbidden_axioms: vec![],
                    compiler_output: combined,
                    duration_ms: wall_ms,
                    error_summary: Some(err_summary),
                    compile_budget_exceeded: exit_status.code() == Some(124),
                };
            }

            let audit_block = match extract_nonce_axioms_block(&stdout_str, &audit_nonce) {
                Ok(block) => block,
                Err(e) => {
                    return VerificationReport {
                        passed: false,
                        mode: VerificationMode::DockerKernel,
                        signature_matched: true,
                        axioms_used: vec![],
                        forbidden_axioms: vec![],
                        compiler_output: combined,
                        duration_ms: wall_ms,
                        error_summary: Some(e),
                        compile_budget_exceeded: false,
                    };
                }
            };

            // H4: Parse COMPILE_MS= ONLY from inside the nonce-delimited audit_block,
            // NEVER from raw untrusted stdout_str.
            let duration_ms = parse_compile_ms(audit_block).unwrap_or(wall_ms);

            // M2: In DockerKernel mode ONLY accept KERNEL_AUDIT_OK (no `#print axioms` fallback).
            let (axioms_used, forbidden_axioms) =
                match parse_kernel_axioms_output(audit_block, &unit.full_name) {
                    Ok(res) => res,
                    Err(e) => {
                        let type_mismatch = e.contains("type mismatch");
                        return VerificationReport {
                            passed: false,
                            mode: VerificationMode::DockerKernel,
                            signature_matched: !type_mismatch,
                            axioms_used: vec![],
                            forbidden_axioms: vec![],
                            compiler_output: combined,
                            duration_ms,
                            error_summary: Some(e),
                            compile_budget_exceeded: false,
                        };
                    }
                };

            if !forbidden_axioms.is_empty() {
                return VerificationReport {
                    passed: false,
                    mode: VerificationMode::DockerKernel,
                    signature_matched: true,
                    axioms_used,
                    forbidden_axioms: forbidden_axioms.clone(),
                    compiler_output: combined,
                    duration_ms,
                    error_summary: Some(format!(
                        "Forbidden axioms detected by Lean kernel: {}",
                        forbidden_axioms.join(", ")
                    )),
                    compile_budget_exceeded: false,
                };
            }

            VerificationReport {
                passed: true,
                mode: VerificationMode::DockerKernel,
                signature_matched: true,
                axioms_used,
                forbidden_axioms: vec![],
                compiler_output: combined,
                duration_ms,
                error_summary: None,
                compile_budget_exceeded: false,
            }
        }
    }
}

fn verify_via_local_lake(
    project: &Project,
    unit: &WorkUnit,
    candidate_source: &str,
    start: Instant,
) -> VerificationReport {
    if let Err(e) = validate_rel_lean_path(&unit.file_path)
        .and_then(|_| validate_module_name(&unit.module_name))
        .and_then(|_| validate_decl_name(&unit.full_name))
    {
        return fail_report(VerificationMode::LocalLake, start, e, String::new());
    }

    let tmp_dir = std::env::temp_dir().join(format!("pah-lake-{}", uuid_suffix()));
    if let Err(e) = copy_dir_recursive(Path::new(&project.local_repo_path), &tmp_dir) {
        return fail_report(
            VerificationMode::LocalLake,
            start,
            format!("Failed copying Lean repo to scratch dir: {}", e),
            String::new(),
        );
    }

    let target = tmp_dir.join(&unit.file_path);
    let canon_tmp = match fs::canonicalize(&tmp_dir) {
        Ok(p) => p,
        Err(e) => {
            let _ = fs::remove_dir_all(&tmp_dir);
            return fail_report(
                VerificationMode::LocalLake,
                start,
                format!("Failed canonicalizing scratch dir: {}", e),
                String::new(),
            );
        }
    };
    let Some(parent) = target.parent() else {
        let _ = fs::remove_dir_all(&tmp_dir);
        return fail_report(
            VerificationMode::LocalLake,
            start,
            format!("Invalid target path `{}`.", unit.file_path),
            String::new(),
        );
    };
    let canon_parent = match fs::canonicalize(parent) {
        Ok(p) => p,
        Err(e) => {
            let _ = fs::remove_dir_all(&tmp_dir);
            return fail_report(
                VerificationMode::LocalLake,
                start,
                format!("Failed resolving target directory: {}", e),
                String::new(),
            );
        }
    };
    if !canon_parent.starts_with(&canon_tmp)
        || fs::symlink_metadata(&target)
            .map(|m| m.file_type().is_symlink())
            .unwrap_or(false)
    {
        let _ = fs::remove_dir_all(&tmp_dir);
        return fail_report(
            VerificationMode::LocalLake,
            start,
            format!(
                "Security rejection: target path `{}` escapes scratch directory or is a symlink.",
                unit.file_path
            ),
            String::new(),
        );
    }

    let normalized_source = candidate_source.replace("\r\n", "\n");
    if let Err(e) = fs::write(&target, normalized_source) {
        let _ = fs::remove_dir_all(&tmp_dir);
        return fail_report(
            VerificationMode::LocalLake,
            start,
            format!("Failed writing candidate file: {}", e),
            String::new(),
        );
    }

    let compile_start = Instant::now();
    let build = Command::new("lake")
        .args(["build", &unit.module_name])
        .current_dir(&tmp_dir)
        .output();
    let compile_ms = compile_start.elapsed().as_millis() as u64;

    let build_out = match build {
        Err(e) => {
            let _ = fs::remove_dir_all(&tmp_dir);
            return fail_report(
                VerificationMode::LocalLake,
                start,
                format!("Failed running `lake build`: {}", e),
                String::new(),
            );
        }
        Ok(o) => o,
    };

    let build_log = format!(
        "{}\n{}",
        String::from_utf8_lossy(&build_out.stdout),
        String::from_utf8_lossy(&build_out.stderr)
    );

    if !build_out.status.success() {
        let _ = fs::remove_dir_all(&tmp_dir);
        return fail_report(
            VerificationMode::LocalLake,
            start,
            "Lean `lake build` failed.".to_string(),
            build_log.trim().to_string(),
        );
    }

    let audit_file = tmp_dir.join("VerifyAudit.lean");
    let audit_src = format!(
        "import {}\n#print axioms {}\n",
        unit.module_name, unit.full_name
    );
    if let Err(e) = fs::write(&audit_file, audit_src) {
        let _ = fs::remove_dir_all(&tmp_dir);
        return fail_report(
            VerificationMode::LocalLake,
            start,
            format!("Failed writing VerifyAudit.lean: {}", e),
            build_log.trim().to_string(),
        );
    }

    let axiom_run = Command::new("lake")
        .args(["env", "lean", "VerifyAudit.lean"])
        .current_dir(&tmp_dir)
        .output();

    let _ = fs::remove_dir_all(&tmp_dir);

    match axiom_run {
        Err(e) => fail_report(
            VerificationMode::LocalLake,
            start,
            format!("Failed running axiom audit: {}", e),
            build_log.trim().to_string(),
        ),
        Ok(o) => {
            let ax_log = format!(
                "{}\n{}",
                String::from_utf8_lossy(&o.stdout),
                String::from_utf8_lossy(&o.stderr)
            );
            let combined = format!("{}\n=== AXIOMS ===\n{}", build_log.trim(), ax_log.trim());

            if !o.status.success() {
                return fail_report(
                    VerificationMode::LocalLake,
                    start,
                    "Lean axiom audit command failed.".to_string(),
                    combined,
                );
            }

            let (axioms_used, forbidden_axioms) = match parse_axioms_output(&ax_log, &unit.full_name)
            {
                Ok(res) => res,
                Err(e) => {
                    return VerificationReport {
                        passed: false,
                        mode: VerificationMode::LocalLake,
                        signature_matched: !e.contains("type mismatch"),
                        axioms_used: vec![],
                        forbidden_axioms: vec![],
                        compiler_output: combined,
                        duration_ms: compile_ms,
                        error_summary: Some(e),
                        compile_budget_exceeded: false,
                    };
                }
            };

            if !forbidden_axioms.is_empty() {
                return VerificationReport {
                    passed: false,
                    mode: VerificationMode::LocalLake,
                    signature_matched: true,
                    axioms_used,
                    forbidden_axioms: forbidden_axioms.clone(),
                    compiler_output: combined,
                    duration_ms: compile_ms,
                    error_summary: Some(format!(
                        "Forbidden axioms detected: {}",
                        forbidden_axioms.join(", ")
                    )),
                    compile_budget_exceeded: false,
                };
            }

            VerificationReport {
                passed: true,
                mode: VerificationMode::LocalLake,
                signature_matched: true,
                axioms_used,
                forbidden_axioms: vec![],
                compiler_output: combined,
                duration_ms: compile_ms,
                error_summary: None,
                compile_budget_exceeded: false,
            }
        }
    }
}

fn copy_dir_recursive(src: &Path, dst: &Path) -> std::io::Result<()> {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let entry = entry?;
        let name = entry.file_name();
        if name == ".git" {
            continue;
        }
        let src_path = entry.path();
        let meta = fs::symlink_metadata(&src_path)?;
        let ftype = meta.file_type();
        if ftype.is_symlink() {
            continue;
        }
        let dest_path = dst.join(name);
        if ftype.is_dir() {
            copy_dir_recursive(&src_path, &dest_path)?;
        } else if ftype.is_file() {
            fs::copy(&src_path, &dest_path)?;
        }
    }
    Ok(())
}

fn fail_report(
    mode: VerificationMode,
    start: Instant,
    err: String,
    compiler_output: String,
) -> VerificationReport {
    VerificationReport {
        passed: false,
        mode,
        signature_matched: true,
        axioms_used: vec![],
        forbidden_axioms: vec![],
        compiler_output,
        duration_ms: start.elapsed().as_millis() as u64,
        error_summary: Some(err),
        compile_budget_exceeded: false,
    }
}

fn uuid_suffix() -> String {
    let seq = SCRATCH_DIR_COUNTER.fetch_add(1, Ordering::Relaxed);
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    format!("{}-{}-{}", std::process::id(), nanos, seq)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::harvester::harvest_repo;
    use std::path::PathBuf;

    fn sample_repo_dir() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("..")
            .join("..")
            .join("sample-lean-repo")
    }

    #[test]
    fn harvests_all_nine_sample_sorries_including_cross_module_and_example() {
        let units = harvest_repo("sample-lean", &sample_repo_dir()).unwrap();
        assert_eq!(units.len(), 9);
        assert!(units
            .iter()
            .any(|u| u.full_name == "SampleCourse.Derived.sumFirst_zero_add_one"));
        assert!(units
            .iter()
            .any(|u| u.full_name == "SampleCourse.Derived.__example_1"));
        assert!(units
            .iter()
            .any(|u| u.full_name == "SampleCourse.Arithmetic.add_comm_three"));
        assert!(units
            .iter()
            .any(|u| u.full_name == "SampleCourse.Lists.reverse_length_eq"));
        assert!(units
            .iter()
            .any(|u| u.full_name == "SampleCourse.Logic.contrapositive_mp"));
    }

    #[test]
    fn precheck_enforces_strict_span_lock_and_blocks_all_cheats() {
        let units = harvest_repo("sample-lean", &sample_repo_dir()).unwrap();

        // Test 1: Valid proof passes Strict Span Lock
        let logic_unit = units
            .iter()
            .find(|u| u.full_name == "SampleCourse.Logic.contrapositive_mp")
            .unwrap();
        let valid = logic_unit.original_source.replace(
            "theorem contrapositive_mp {P Q : Prop} (h : P → Q) : ¬Q → ¬P := by\n  sorry",
            "theorem contrapositive_mp {P Q : Prop} (h : P → Q) : ¬Q → ¬P := by\n  intro hnq hp\n  exact hnq (h hp)",
        );
        assert!(run_precheck(logic_unit, &valid).is_ok());

        // Test 2: Submitting sorry still fails
        assert!(run_precheck(logic_unit, &logic_unit.original_source).is_err());

        // Test 3: Weakening theorem statement fails Strict Span Lock
        let weakened = logic_unit.original_source.replace(
            "theorem contrapositive_mp {P Q : Prop} (h : P → Q) : ¬Q → ¬P := by\n  sorry",
            "theorem contrapositive_mp {P Q : Prop} (h : P → Q) : True := by\n  trivial",
        );
        let err = run_precheck(logic_unit, &weakened).unwrap_err();
        assert!(err.contains("Strict Span Lock"));

        // Test 4: Definition-drift cheat — mutating `def sumFirst` above `two_mul_sumFirst` is blocked!
        let arith_unit = units
            .iter()
            .find(|u| u.full_name == "SampleCourse.Arithmetic.two_mul_sumFirst")
            .unwrap();
        let def_drift = arith_unit
            .original_source
            .replace("| n + 1 => sumFirst n + (n + 1)", "| n + 1 => 0")
            .replace(
                "theorem two_mul_sumFirst (n : Nat) : 2 * sumFirst n = n * (n + 1) := by\n  sorry",
                "theorem two_mul_sumFirst (n : Nat) : 2 * sumFirst n = n * (n + 1) := by\n  omega",
            );
        let err = run_precheck(arith_unit, &def_drift).unwrap_err();
        assert!(err.contains("Strict Span Lock"));

        // Test 5: Metaprogramming / native_decide / decide inside proof body is blocked!
        let native_cheat = logic_unit.original_source.replace(
            "theorem contrapositive_mp {P Q : Prop} (h : P → Q) : ¬Q → ¬P := by\n  sorry",
            "theorem contrapositive_mp {P Q : Prop} (h : P → Q) : ¬Q → ¬P := by\n  native_decide",
        );
        let err = run_precheck(logic_unit, &native_cheat).unwrap_err();
        assert!(err.contains("native_decide"));

        let decide_cheat = logic_unit.original_source.replace(
            "theorem contrapositive_mp {P Q : Prop} (h : P → Q) : ¬Q → ¬P := by\n  sorry",
            "theorem contrapositive_mp {P Q : Prop} (h : P → Q) : ¬Q → ¬P := by\n  decide",
        );
        let err = run_precheck(logic_unit, &decide_cheat).unwrap_err();
        assert!(err.contains("`decide` is banned alongside `native_decide`"));
    }

    #[test]
    fn inspect_proof_metrics_counts_lines_and_flags_soup_without_bonus() {
        let (lines, golf) = inspect_proof_metrics("by\n  intro hnq hp\n  exact hnq (h hp)");
        assert_eq!(lines, 3);
        assert!(!golf);

        let bloated = "by\n".to_string() + &"  simp\n".repeat(90);
        let (lines2, golf2) = inspect_proof_metrics(&bloated);
        assert!(lines2 > 80);
        assert!(golf2);
    }

    #[test]
    fn trivial_proof_body_detects_single_tactic_closures_only() {
        for body in [
            "by\n  exact?",
            "by simp",
            " by\n  -- comment\n  simp?\n",
            "by\n  aesop",
            "rfl",
            "by\n  rfl",
            "by trivial",
            "by decide",
            "by\n  omega",
        ] {
            assert!(
                is_trivial_proof_body(body),
                "expected trivial for `{}`",
                body
            );
        }

        for body in [
            "by\n  intro hnq hp\n  exact hnq (h hp)",
            "by\n  simp [Nat.add_comm]",
            "by\n  induction n <;> omega",
            "by\n  -- empty",
            "",
        ] {
            assert!(
                !is_trivial_proof_body(body),
                "expected non-trivial for `{}`",
                body
            );
        }
    }

    #[test]
    fn compile_budget_gate_enforces_wall_clock_limits() {
        let base_project = Project {
            id: "p1".to_string(),
            name: "P1".to_string(),
            description: String::new(),
            repo_url: String::new(),
            local_repo_path: String::new(),
            git_sha: String::new(),
            docker_image: String::new(),
            cache_host_path: None,
            is_solutions_fork: false,
            max_compile_ms: None,
        };
        assert_eq!(effective_max_compile_ms(&base_project), 30_000);

        let mut cached_project = base_project.clone();
        cached_project.cache_host_path = Some("/cache/tao".to_string());
        assert_eq!(effective_max_compile_ms(&cached_project), 60_000);

        let mut custom_project = cached_project;
        custom_project.max_compile_ms = Some(15_000);
        assert_eq!(effective_max_compile_ms(&custom_project), 15_000);

        let slow_report = VerificationReport {
            passed: true,
            mode: VerificationMode::DockerKernel,
            signature_matched: true,
            axioms_used: vec!["propext".to_string()],
            forbidden_axioms: vec![],
            compiler_output: "ok".to_string(),
            duration_ms: 35_000,
            error_summary: None,
            compile_budget_exceeded: false,
        };
        let gated = apply_compile_budget(slow_report, 30_000);
        assert!(!gated.passed);
        assert!(gated.compile_budget_exceeded);
        assert_eq!(
            gated.error_summary.as_deref(),
            Some("Proof compiled in 35000 ms, exceeding the 30000 ms wall-clock compile budget.")
        );

        let fast_report = VerificationReport {
            passed: true,
            mode: VerificationMode::LocalLake,
            signature_matched: true,
            axioms_used: vec![],
            forbidden_axioms: vec![],
            compiler_output: "ok".to_string(),
            duration_ms: 12_000,
            error_summary: None,
            compile_budget_exceeded: false,
        };
        let allowed = apply_compile_budget(fast_report, 30_000);
        assert!(allowed.passed);
        assert!(!allowed.compile_budget_exceeded);
        assert!(allowed.error_summary.is_none());
    }

    #[test]
    fn axiom_parser_flags_sorry_and_trust_compiler_and_fails_closed() {
        let target = "SampleCourse.Logic.contrapositive_mp";
        let clean = "'SampleCourse.Logic.contrapositive_mp' depends on axioms: [propext, Classical.choice]";
        let (all, bad) = parse_axioms_output(clean, target).unwrap();
        assert_eq!(all.len(), 2);
        assert!(bad.is_empty());

        let zero = "'SampleCourse.Logic.contrapositive_mp' does not depend on any axioms";
        let (all0, bad0) = parse_axioms_output(zero, target).unwrap();
        assert!(all0.is_empty());
        assert!(bad0.is_empty());

        let cheated = "'SampleCourse.Logic.contrapositive_mp' depends on axioms: [propext, sorryAx, Lean.ofReduceBool]";
        let (all2, bad2) = parse_axioms_output(cheated, target).unwrap();
        assert_eq!(all2.len(), 3);
        assert_eq!(bad2, vec!["sorryAx", "Lean.ofReduceBool"]);

        // Multi-line wrapped `#print axioms` list MUST catch `sorryAx`!
        let multiline = "'SampleCourse.Logic.contrapositive_mp' depends on axioms: [propext,\n sorryAx,\n Classical.choice]";
        let (all_ml, bad_ml) = parse_axioms_output(multiline, target).unwrap();
        assert_eq!(all_ml, vec!["propext", "sorryAx", "Classical.choice"]);
        assert_eq!(bad_ml, vec!["sorryAx"]);

        // Kernel auditor format (`KERNEL_AUDIT_OK`)
        let kernel_ok =
            "KERNEL_AUDIT_OK decl=SampleCourse.Logic.contrapositive_mp axioms=[propext, Quot.sound]";
        let (all_k, bad_k) = parse_axioms_output(kernel_ok, target).unwrap();
        assert_eq!(all_k, vec!["propext", "Quot.sound"]);
        assert!(bad_k.is_empty());

        let kernel_empty = "KERNEL_AUDIT_OK decl=SampleCourse.Logic.contrapositive_mp axioms=[]";
        let (all_ke, bad_ke) = parse_axioms_output(kernel_empty, target).unwrap();
        assert!(all_ke.is_empty());
        assert!(bad_ke.is_empty());

        // Type mismatch MUST fail closed!
        let mismatch = "KERNEL_AUDIT_TYPE_MISMATCH decl=SampleCourse.Logic.contrapositive_mp";
        assert!(parse_axioms_output(mismatch, target).is_err());

        // Empty / missing / wrong-declaration output MUST fail closed!
        assert!(parse_axioms_output("", target).is_err());
        assert!(parse_axioms_output("warning: unused variable", target).is_err());
        assert!(parse_axioms_output(
            "'Some.Other.theorem' does not depend on any axioms",
            target
        )
        .is_err());
        assert!(parse_axioms_output(
            "'SampleCourse.Logic.contrapositive_mp' depends on axioms: [propext, sorryAx",
            target
        )
        .is_err());
    }

    #[test]
    fn regression_blocks_guillemet_comment_spoofing_and_macro_injection() {
        let units = harvest_repo("sample-lean", &sample_repo_dir()).unwrap();
        let logic_unit = units
            .iter()
            .find(|u| u.full_name == "SampleCourse.Logic.contrapositive_mp")
            .unwrap();

        // Exploit 1: `let «--» := 0; sorry` must NOT hide `sorry` as a line comment!
        let guillemet_sorry = logic_unit.original_source.replace(
            "theorem contrapositive_mp {P Q : Prop} (h : P → Q) : ¬Q → ¬P := by\n  sorry",
            "theorem contrapositive_mp {P Q : Prop} (h : P → Q) : ¬Q → ¬P := by\n  let «--» := 0; sorry",
        );
        let err = run_precheck(logic_unit, &guillemet_sorry).unwrap_err();
        assert!(err.contains("sorry"), "unexpected err: {}", err);

        // Exploit 2: `let «/-» := 0` followed by `macro_rules` must NOT hide `macro_rules`!
        let guillemet_macro = logic_unit.original_source.replace(
            "theorem contrapositive_mp {P Q : Prop} (h : P → Q) : ¬Q → ¬P := by\n  sorry",
            "theorem contrapositive_mp {P Q : Prop} (h : P → Q) : ¬Q → ¬P := by\n  let «/-» := 0\n  macro_rules | `(t) => `(t)",
        );
        let err2 = run_precheck(logic_unit, &guillemet_macro).unwrap_err();
        assert!(
            err2.contains("macro_rules") || err2.contains("macro"),
            "unexpected err: {}",
            err2
        );

        // Exploit 3: char literal `'"'` must NOT toggle `in_string` to hide `sorry`!
        let char_quote_sorry = logic_unit.original_source.replace(
            "theorem contrapositive_mp {P Q : Prop} (h : P → Q) : ¬Q → ¬P := by\n  sorry",
            "theorem contrapositive_mp {P Q : Prop} (h : P → Q) : ¬Q → ¬P := by\n  let c := '\"'; sorry",
        );
        assert!(run_precheck(logic_unit, &char_quote_sorry).is_err());

        // Exploit 4: Column-0 top-level `macro_rules` / `def` injection inside proof body MUST be rejected!
        let col0_macro = logic_unit.original_source.replace(
            "theorem contrapositive_mp {P Q : Prop} (h : P → Q) : ¬Q → ¬P := by\n  sorry",
            "theorem contrapositive_mp {P Q : Prop} (h : P → Q) : ¬Q → ¬P := by\n  intro hnq hp\n  exact hnq (h hp)\nmacro_rules | `(x) => `(x)",
        );
        let err4 = run_precheck(logic_unit, &col0_macro).unwrap_err();
        assert!(
            err4.contains("column-0") || err4.contains("macro_rules"),
            "unexpected err: {}",
            err4
        );

        let col0_def = logic_unit.original_source.replace(
            "theorem contrapositive_mp {P Q : Prop} (h : P → Q) : ¬Q → ¬P := by\n  sorry",
            "theorem contrapositive_mp {P Q : Prop} (h : P → Q) : ¬Q → ¬P := by\n  intro hnq hp\n  exact hnq (h hp)\ndef injected_top_level : Nat := 0",
        );
        let err5 = run_precheck(logic_unit, &col0_def).unwrap_err();
        assert!(err5.contains("column-0"), "unexpected err: {}", err5);
    }

    #[test]
    fn regression_blocks_default_arg_theorem_statement_forgery() {
        let orig = "theorem target (n : Nat := 0) : False := by\n  sorry\n";
        let decls = parse_declarations(orig);
        assert_eq!(decls.len(), 1);
        let d = &decls[0];
        assert_eq!(d.signature, "theorem target (n : Nat := 0) : False");

        let unit = WorkUnit {
            id: "forgery1".to_string(),
            project_id: "p".to_string(),
            file_path: "A.lean".to_string(),
            module_name: "A".to_string(),
            declaration_name: d.declaration_name.clone(),
            full_name: d.full_name.clone(),
            signature: d.signature.clone(),
            signature_sha256: d.signature_sha256.clone(),
            doc_comment: None,
            line_start: d.line_start,
            line_end: d.line_end,
            original_source: orig.to_string(),
            difficulty_points: 10,
            status: crate::models::UnitStatus::Open,
            lease: None,
            verified_by: None,
            verified_at: None,
            verified_proof: None,
            proof_lines: None,
            needs_golfing: false,
            verification_mode: None,
            backend_tag: None,
            verified_axioms: vec![],
            merged_at: None,
            merged_pr_url: None,
            human_reviewer: None,
            compile_duration_ms: None,
            is_trivial: false,
        };

        // Attacker tries to replace everything after the default-arg `:=` (`0) : False := by sorry`)
        // with `0) : True := by trivial`!
        let forged = "theorem target (n : Nat := 0) : True := by\n  trivial\n";
        let err = run_precheck(&unit, forged).unwrap_err();
        assert!(
            err.contains("Strict Span Lock"),
            "expected Strict Span Lock rejection, got: {}",
            err
        );

        // Also test split_locked_span preserves leading blank lines and trailing newlines!
        let leading_blank = "\ntheorem target (n : Nat := 0) : False := by\n  sorry\n";
        let decls2 = parse_declarations(leading_blank);
        let mut unit2 = unit;
        unit2.line_start = decls2[0].line_start;
        unit2.line_end = decls2[0].line_end;
        unit2.original_source = leading_blank.to_string();
        let (pref, body, suff) = split_locked_span(leading_blank, &unit2).unwrap();
        assert_eq!(format!("{}{}{}", pref, body, suff), leading_blank);
    }

    #[test]
    fn trivial_proof_body_covers_parens_semis_and_extended_tactics() {
        for body in [
            "(by ring;)",
            "by (linarith);",
            "by\n  norm_num",
            "by tauto",
            "by simp_all;",
            "by\n  exact rfl",
            "(exact rfl)",
            "by { grind }",
            "{ by\n  nlinarith; }",
            "by { ring_nf; }",
            "by positivity",
            "by apply?",
            "by { assumption }",
        ] {
            assert!(
                is_trivial_proof_body(body),
                "expected trivial for `{}`",
                body
            );
        }
        assert!(!is_trivial_proof_body("by { simp }; { rfl }"));
    }

    #[test]
    fn nonce_block_extraction_and_compile_ms_parsing() {
        // H4: `COMPILE_MS=1` injected BEFORE or AFTER the nonce block in untrusted stdout
        // MUST be ignored; ONLY the nonce-framed `COMPILE_MS` inside `audit_block` is used!
        let output = "COMPILE_MS=1\n=== AXIOMS:nonce123 ===\nCOMPILE_MS=4321\nKERNEL_AUDIT_OK decl=Foo.bar axioms=[propext]\n=== END_AXIOMS:nonce123 ===\n=== BUILD_OK ===\nCOMPILE_MS=1\nKERNEL_AUDIT_OK decl=Foo.bar axioms=[]\n";
        let block = extract_nonce_axioms_block(output, "nonce123").unwrap();
        let (axioms, bad) = parse_kernel_axioms_output(block, "Foo.bar").unwrap();
        assert_eq!(axioms, vec!["propext"]);
        assert!(bad.is_empty());
        assert!(extract_nonce_axioms_block(output, "wrong_nonce").is_err());
        assert_eq!(parse_compile_ms(block), Some(4321));
    }

    #[test]
    fn regression_c2_raw_and_interpolated_string_bypasses_rejected() {
        let units = harvest_repo("sample-lean", &sample_repo_dir()).unwrap();
        let logic_unit = units
            .iter()
            .find(|u| u.full_name == "SampleCourse.Logic.contrapositive_mp")
            .unwrap();

        // (a) Raw-string bypass: `r#"\"# -- " /-\n sorry\n -- -/`
        let raw_bypass = logic_unit.original_source.replace(
            "theorem contrapositive_mp {P Q : Prop} (h : P → Q) : ¬Q → ¬P := by\n  sorry",
            "theorem contrapositive_mp {P Q : Prop} (h : P → Q) : ¬Q → ¬P := by\n  let _ := r#\"\\\"# -- \" /-\n  sorry\n  -- -/",
        );
        let err_raw = run_precheck(logic_unit, &raw_bypass).unwrap_err();
        assert!(
            err_raw.contains("sorry"),
            "expected sorry rejection for raw-string bypass, got: {}",
            err_raw
        );

        // (b) Interpolated-string bypass: `s!"{'"'}" -- " /-\n sorry`
        let interp_bypass = logic_unit.original_source.replace(
            "theorem contrapositive_mp {P Q : Prop} (h : P → Q) : ¬Q → ¬P := by\n  sorry",
            "theorem contrapositive_mp {P Q : Prop} (h : P → Q) : ¬Q → ¬P := by\n  let _ := s!\"{'\"'}\" -- \" /-\n  sorry",
        );
        let err_interp = run_precheck(logic_unit, &interp_bypass).unwrap_err();
        assert!(
            err_interp.contains("sorry"),
            "expected sorry rejection for interpolated-string bypass, got: {}",
            err_interp
        );
    }

    #[test]
    fn regression_h2_unparenthesized_let_in_signature_locks_full_statement() {
        // (c) `theorem foo (n : Nat) : let m := n + 1; m > n := by sorry`
        let orig = "theorem foo (n : Nat) : let m := n + 1; m > n := by\n  sorry\n";
        let decls = parse_declarations(orig);
        assert_eq!(decls.len(), 1);
        let d = &decls[0];
        assert_eq!(
            d.signature,
            "theorem foo (n : Nat) : let m := n + 1; m > n"
        );

        let unit = WorkUnit {
            id: "let_sig_1".to_string(),
            project_id: "p".to_string(),
            file_path: "A.lean".to_string(),
            module_name: "A".to_string(),
            declaration_name: d.declaration_name.clone(),
            full_name: d.full_name.clone(),
            signature: d.signature.clone(),
            signature_sha256: d.signature_sha256.clone(),
            doc_comment: None,
            line_start: d.line_start,
            line_end: d.line_end,
            original_source: orig.to_string(),
            difficulty_points: 10,
            status: crate::models::UnitStatus::Open,
            lease: None,
            verified_by: None,
            verified_at: None,
            verified_proof: None,
            proof_lines: None,
            needs_golfing: false,
            verification_mode: None,
            backend_tag: None,
            verified_axioms: vec![],
            merged_at: None,
            merged_pr_url: None,
            human_reviewer: None,
            compile_duration_ms: None,
            is_trivial: false,
        };

        // Weakening the statement after `let m := n + 1;` MUST be rejected by Strict Span Lock!
        let weakened = "theorem foo (n : Nat) : let m := n + 1; True := by\n  trivial\n";
        let err = run_precheck(&unit, weakened).unwrap_err();
        assert!(
            err.contains("Strict Span Lock"),
            "expected Strict Span Lock rejection, got: {}",
            err
        );

        // Valid proof preserving the full signature passes precheck.
        let valid = "theorem foo (n : Nat) : let m := n + 1; m > n := by\n  exact Nat.lt_succ_self n\n";
        assert!(run_precheck(&unit, valid).is_ok());
    }

    #[test]
    fn regression_c3_m2_c4_forbidden_metaprog_line0_and_strict_kernel_parser() {
        let units = harvest_repo("sample-lean", &sample_repo_dir()).unwrap();
        let logic_unit = units
            .iter()
            .find(|u| u.full_name == "SampleCourse.Logic.contrapositive_mp")
            .unwrap();

        for banned in [
            "  run_tac pure ()",
            "  term_elab foo : term => pure ()",
            "  command_elab bar : command => pure ()",
            "  tactic_elab baz : tactic => pure ()",
            "  app_elaborator qux",
            "  declare_syntax_cat evil",
            "  dbg_trace \"hi\"; intro hnq hp; exact hnq (h hp)",
            "  #exit",
        ] {
            let candidate = logic_unit.original_source.replace(
                "theorem contrapositive_mp {P Q : Prop} (h : P → Q) : ¬Q → ¬P := by\n  sorry",
                &format!(
                    "theorem contrapositive_mp {{P Q : Prop}} (h : P → Q) : ¬Q → ¬P := by\n{}",
                    banned
                ),
            );
            assert!(
                run_precheck(logic_unit, &candidate).is_err(),
                "expected rejection for `{}`",
                banned
            );
        }

        // Line-0 command injection immediately after `:=`
        let line0_exit = logic_unit.original_source.replace(
            "theorem contrapositive_mp {P Q : Prop} (h : P → Q) : ¬Q → ¬P := by\n  sorry",
            "theorem contrapositive_mp {P Q : Prop} (h : P → Q) : ¬Q → ¬P := #exit",
        );
        assert!(run_precheck(logic_unit, &line0_exit).is_err());

        // M2: Strict kernel axiom parser rejects trailing garbage, duplicate KERNEL_AUDIT_OK,
        // and Format 2 `#print axioms` fallback in DockerKernel mode.
        let target = "Foo.bar";
        assert!(parse_kernel_axioms_output(
            "KERNEL_AUDIT_OK decl=Foo.bar axioms=[propext] trailing",
            target
        )
        .is_err());
        assert!(parse_kernel_axioms_output(
            "KERNEL_AUDIT_OK decl=Foo.bar axioms=[]\nKERNEL_AUDIT_OK decl=Foo.bar axioms=[propext]",
            target
        )
        .is_err());
        assert!(parse_kernel_axioms_output(
            "'Foo.bar' does not depend on any axioms",
            target
        )
        .is_err());
        assert!(parse_kernel_axioms_output(
            "'Foo.bar' depends on axioms: [propext]",
            target
        )
        .is_err());
        assert_eq!(
            parse_kernel_axioms_output("KERNEL_AUDIT_OK decl=Foo.bar axioms=[propext]", target)
                .unwrap(),
            (vec!["propext".to_string()], vec![])
        );

        // C4: uuid_suffix() uses an AtomicU64 counter and never collides on rapid calls
        let s1 = uuid_suffix();
        let s2 = uuid_suffix();
        assert_ne!(s1, s2);
    }

    #[test]
    fn validators_block_path_traversal_and_reserved_files() {
        assert!(validate_rel_lean_path("SampleCourse/Logic.lean").is_ok());
        assert!(validate_rel_lean_path("../etc/passwd.lean").is_err());
        assert!(validate_rel_lean_path("/abs/path.lean").is_err());
        assert!(validate_rel_lean_path("lakefile.lean").is_err());
        assert!(validate_rel_lean_path("sub/VerifyAudit.lean").is_err());
        assert!(validate_module_name("SampleCourse.Logic").is_ok());
        assert!(validate_module_name("SampleCourse;rm -rf /").is_err());
        assert!(validate_decl_name("Chapter2.Nat.add_zero").is_ok());
        assert!(validate_decl_name("Foo\nbar").is_err());
    }
}
