use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use std::sync::OnceLock;

use anyhow::{Context, Result};
use regex::Regex;
use sha2::{Digest, Sha256};
use walkdir::WalkDir;

use crate::models::{Project, UnitStatus, VerificationMode, WorkUnit};

fn is_ident_continue(ch: char) -> bool {
    ch.is_alphanumeric() || ch == '_' || ch == '\'' || ch == '\u{00BB}'
}

/// Match a Lean 4 character literal starting at `s` (e.g. `'a'`, `'"'`, `'\''`, `'\\'` , `'\x41'`, `'\u0041'`).
/// Returns the byte length of the literal if valid.
fn lex_char_literal(s: &str) -> Option<usize> {
    let mut chars = s.chars();
    if chars.next()? != '\'' {
        return None;
    }
    let c1 = chars.next()?;
    if c1 == '\\' {
        let c2 = chars.next()?;
        match c2 {
            'x' => {
                let h1 = chars.next()?;
                let h2 = chars.next()?;
                if !h1.is_ascii_hexdigit() || !h2.is_ascii_hexdigit() {
                    return None;
                }
                if chars.next()? != '\'' {
                    return None;
                }
                Some(1 + 1 + 1 + 2 + 1)
            }
            'u' => {
                for _ in 0..4 {
                    if !chars.next()?.is_ascii_hexdigit() {
                        return None;
                    }
                }
                if chars.next()? != '\'' {
                    return None;
                }
                Some(1 + 1 + 1 + 4 + 1)
            }
            _ => {
                if chars.next()? != '\'' {
                    return None;
                }
                Some(1 + 1 + c2.len_utf8() + 1)
            }
        }
    } else if c1 != '\'' && c1 != '\n' && c1 != '\r' {
        if chars.next()? != '\'' {
            return None;
        }
        Some(1 + c1.len_utf8() + 1)
    } else {
        None
    }
}

/// Lexer mode stack shared by `strip_lean_comments` and `find_top_level_assign` so both handle
/// Lean 4 comments (`--`, nested `/- ... -/`), normal strings (`"..."`), raw strings
/// (`r"..."`, `r#"..."#`, `r##"..."##`), interpolated strings (`s!"..."`, `m!"..."`, `f!"..."`
/// with arbitrarily nested `{...}` expressions), character literals (`'"'`, `'\''`, etc.),
/// and French-guillemet identifiers (`«...»`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LexMode {
    Code { interp_expr: bool, brace_depth: usize },
    String,
    RawString { hashes: usize },
    InterpString,
    Guillemet,
    BlockComment { depth: usize },
}

/// If `bytes` begins a Lean 4 raw string literal (`r"..."`, `r#"..."#`, `r##"..."##`, ...),
/// return `(opening_byte_len, hash_count)`.
fn lex_raw_string_open(bytes: &[u8]) -> Option<(usize, usize)> {
    if bytes.first() != Some(&b'r') {
        return None;
    }
    let mut j = 1;
    while j < bytes.len() && bytes[j] == b'#' {
        j += 1;
    }
    if j < bytes.len() && bytes[j] == b'"' {
        Some((j + 1, j - 1))
    } else {
        None
    }
}

/// Strip Lean 4 line comments (`-- ...`) and nested block comments (`/- ... -/`)
/// while preserving newlines so line offsets remain identical, and properly lexing
/// Lean 4 normal strings, raw strings (`r#"..."#`), interpolated strings (`s!"..."`),
/// character literals (`'"'`, `'\''`, etc.), and French-guillemet identifiers (`«...»`).
pub fn strip_lean_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    let mut stack: Vec<LexMode> = vec![LexMode::Code {
        interp_expr: false,
        brace_depth: 0,
    }];
    let mut prev_ident = false;

    while i < bytes.len() {
        let mode = *stack.last().unwrap();
        match mode {
            LexMode::BlockComment { depth } => {
                if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                    if let Some(LexMode::BlockComment { depth: d }) = stack.last_mut() {
                        *d = depth + 1;
                    }
                    i += 2;
                } else if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                    i += 2;
                    if depth <= 1 {
                        stack.pop();
                        if !out.is_empty() && !out.ends_with(|c: char| c.is_whitespace()) {
                            out.push(' ');
                        }
                        prev_ident = false;
                    } else if let Some(LexMode::BlockComment { depth: d }) = stack.last_mut() {
                        *d = depth - 1;
                    }
                } else {
                    if bytes[i] == b'\n' {
                        out.push('\n');
                    }
                    i += 1;
                }
            }

            LexMode::Guillemet => {
                let ch = src[i..].chars().next().unwrap();
                out.push(ch);
                i += ch.len_utf8();
                if ch == '\u{00BB}' {
                    stack.pop();
                    prev_ident = true;
                }
            }

            LexMode::String => {
                let ch = src[i..].chars().next().unwrap();
                out.push(ch);
                if ch == '\\' && i + 1 < bytes.len() {
                    i += 1;
                    let next_ch = src[i..].chars().next().unwrap();
                    out.push(next_ch);
                    i += next_ch.len_utf8();
                } else {
                    i += ch.len_utf8();
                    if ch == '"' {
                        stack.pop();
                        prev_ident = false;
                    }
                }
            }

            LexMode::RawString { hashes } => {
                if bytes[i] == b'"'
                    && i + 1 + hashes <= bytes.len()
                    && bytes[i + 1..i + 1 + hashes].iter().all(|&b| b == b'#')
                {
                    let close_len = 1 + hashes;
                    out.push_str(&src[i..i + close_len]);
                    i += close_len;
                    stack.pop();
                    prev_ident = false;
                } else {
                    let ch = src[i..].chars().next().unwrap();
                    out.push(ch);
                    i += ch.len_utf8();
                }
            }

            LexMode::InterpString => {
                let ch = src[i..].chars().next().unwrap();
                out.push(ch);
                if ch == '\\' && i + 1 < bytes.len() {
                    i += 1;
                    let next_ch = src[i..].chars().next().unwrap();
                    out.push(next_ch);
                    i += next_ch.len_utf8();
                } else if ch == '"' {
                    i += 1;
                    stack.pop();
                    prev_ident = false;
                } else if ch == '{' {
                    i += 1;
                    stack.push(LexMode::Code {
                        interp_expr: true,
                        brace_depth: 0,
                    });
                    prev_ident = false;
                } else {
                    i += ch.len_utf8();
                }
            }

            LexMode::Code {
                interp_expr,
                brace_depth,
            } => {
                let ch = src[i..].chars().next().unwrap();

                if interp_expr {
                    if ch == '}' {
                        out.push('}');
                        i += 1;
                        if brace_depth == 0 {
                            stack.pop();
                        } else if let Some(LexMode::Code { brace_depth: bd, .. }) = stack.last_mut()
                        {
                            *bd = brace_depth - 1;
                        }
                        prev_ident = false;
                        continue;
                    }
                    if ch == '{' {
                        out.push('{');
                        i += 1;
                        if let Some(LexMode::Code { brace_depth: bd, .. }) = stack.last_mut() {
                            *bd = brace_depth + 1;
                        }
                        prev_ident = false;
                        continue;
                    }
                }

                if ch == '\u{00AB}' {
                    out.push(ch);
                    i += ch.len_utf8();
                    stack.push(LexMode::Guillemet);
                    prev_ident = false;
                    continue;
                }

                if !prev_ident && bytes[i] == b'r' {
                    if let Some((open_len, hashes)) = lex_raw_string_open(&bytes[i..]) {
                        out.push_str(&src[i..i + open_len]);
                        i += open_len;
                        stack.push(LexMode::RawString { hashes });
                        prev_ident = false;
                        continue;
                    }
                }

                if prev_ident
                    && bytes[i] == b'!'
                    && i + 1 < bytes.len()
                    && bytes[i + 1] == b'"'
                {
                    out.push_str("!\"");
                    i += 2;
                    stack.push(LexMode::InterpString);
                    prev_ident = false;
                    continue;
                }

                if ch == '"' {
                    out.push('"');
                    i += 1;
                    stack.push(LexMode::String);
                    prev_ident = false;
                    continue;
                }

                if ch == '\'' && !prev_ident {
                    if let Some(len) = lex_char_literal(&src[i..]) {
                        out.push_str(&src[i..i + len]);
                        i += len;
                        prev_ident = false;
                        continue;
                    }
                }

                if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                    i += 2;
                    stack.push(LexMode::BlockComment { depth: 1 });
                    prev_ident = false;
                    continue;
                }

                if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
                    while i < bytes.len() && bytes[i] != b'\n' {
                        i += 1;
                    }
                    prev_ident = false;
                    continue;
                }

                out.push(ch);
                i += ch.len_utf8();
                prev_ident = is_ident_continue(ch);
            }
        }
    }

    out
}

/// Lexer-aware scanner that locates the byte offset of the first top-level `:=`
/// (delimiter depth 0 for `()`, `{}`, `[]`, `⦃⦄`), skipping Lean comments (`--`, nested `/- ... -/`),
/// normal/raw/interpolated strings, character literals, `«...»` guillemet identifiers, and
/// unparenthesized `let`/`have` local bindings inside a theorem's return type.
pub fn find_top_level_assign(block: &str) -> Option<usize> {
    let bytes = block.as_bytes();
    let mut i = 0;
    let mut delim_depth: usize = 0;
    let mut pending_local_assign: usize = 0;
    let mut stack: Vec<LexMode> = vec![LexMode::Code {
        interp_expr: false,
        brace_depth: 0,
    }];
    let mut prev_ident = false;

    while i < bytes.len() {
        let mode = *stack.last().unwrap();
        match mode {
            LexMode::BlockComment { depth } => {
                if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                    if let Some(LexMode::BlockComment { depth: d }) = stack.last_mut() {
                        *d = depth + 1;
                    }
                    i += 2;
                } else if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                    i += 2;
                    if depth <= 1 {
                        stack.pop();
                        prev_ident = false;
                    } else if let Some(LexMode::BlockComment { depth: d }) = stack.last_mut() {
                        *d = depth - 1;
                    }
                } else {
                    i += 1;
                }
            }

            LexMode::Guillemet => {
                let ch = block[i..].chars().next().unwrap();
                i += ch.len_utf8();
                if ch == '\u{00BB}' {
                    stack.pop();
                    prev_ident = true;
                }
            }

            LexMode::String => {
                let ch = block[i..].chars().next().unwrap();
                if ch == '\\' && i + 1 < bytes.len() {
                    i += 1;
                    let next_ch = block[i..].chars().next().unwrap();
                    i += next_ch.len_utf8();
                } else {
                    i += ch.len_utf8();
                    if ch == '"' {
                        stack.pop();
                        prev_ident = false;
                    }
                }
            }

            LexMode::RawString { hashes } => {
                if bytes[i] == b'"'
                    && i + 1 + hashes <= bytes.len()
                    && bytes[i + 1..i + 1 + hashes].iter().all(|&b| b == b'#')
                {
                    i += 1 + hashes;
                    stack.pop();
                    prev_ident = false;
                } else {
                    let ch = block[i..].chars().next().unwrap();
                    i += ch.len_utf8();
                }
            }

            LexMode::InterpString => {
                let ch = block[i..].chars().next().unwrap();
                if ch == '\\' && i + 1 < bytes.len() {
                    i += 1;
                    let next_ch = block[i..].chars().next().unwrap();
                    i += next_ch.len_utf8();
                } else if ch == '"' {
                    i += 1;
                    stack.pop();
                    prev_ident = false;
                } else if ch == '{' {
                    i += 1;
                    stack.push(LexMode::Code {
                        interp_expr: true,
                        brace_depth: 0,
                    });
                    prev_ident = false;
                } else {
                    i += ch.len_utf8();
                }
            }

            LexMode::Code {
                interp_expr,
                brace_depth,
            } => {
                let ch = block[i..].chars().next().unwrap();

                if interp_expr {
                    if ch == '}' {
                        i += 1;
                        if brace_depth == 0 {
                            stack.pop();
                        } else if let Some(LexMode::Code { brace_depth: bd, .. }) = stack.last_mut()
                        {
                            *bd = brace_depth - 1;
                        }
                        prev_ident = false;
                        continue;
                    }
                    if ch == '{' {
                        i += 1;
                        if let Some(LexMode::Code { brace_depth: bd, .. }) = stack.last_mut() {
                            *bd = brace_depth + 1;
                        }
                        prev_ident = false;
                        continue;
                    }
                }

                if ch == '\u{00AB}' {
                    i += ch.len_utf8();
                    stack.push(LexMode::Guillemet);
                    prev_ident = false;
                    continue;
                }

                if !prev_ident && bytes[i] == b'r' {
                    if let Some((open_len, hashes)) = lex_raw_string_open(&bytes[i..]) {
                        i += open_len;
                        stack.push(LexMode::RawString { hashes });
                        prev_ident = false;
                        continue;
                    }
                }

                if prev_ident
                    && bytes[i] == b'!'
                    && i + 1 < bytes.len()
                    && bytes[i + 1] == b'"'
                {
                    i += 2;
                    stack.push(LexMode::InterpString);
                    prev_ident = false;
                    continue;
                }

                if ch == '"' {
                    i += 1;
                    stack.push(LexMode::String);
                    prev_ident = false;
                    continue;
                }

                if ch == '\'' && !prev_ident {
                    if let Some(len) = lex_char_literal(&block[i..]) {
                        i += len;
                        prev_ident = false;
                        continue;
                    }
                }

                if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                    i += 2;
                    stack.push(LexMode::BlockComment { depth: 1 });
                    prev_ident = false;
                    continue;
                }

                if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
                    while i < bytes.len() && bytes[i] != b'\n' {
                        i += 1;
                    }
                    prev_ident = false;
                    continue;
                }

                if interp_expr {
                    i += ch.len_utf8();
                    prev_ident = is_ident_continue(ch);
                    continue;
                }

                if !prev_ident && ch.is_ascii_alphabetic() {
                    let start_ident = i;
                    while i < bytes.len() {
                        let c = block[i..].chars().next().unwrap();
                        if is_ident_continue(c) {
                            i += c.len_utf8();
                        } else {
                            break;
                        }
                    }
                    let ident = &block[start_ident..i];
                    if delim_depth == 0
                        && matches!(ident, "let" | "have" | "letI" | "haveI" | "let_fun")
                    {
                        pending_local_assign += 1;
                    }
                    prev_ident = true;
                    continue;
                }

                match ch {
                    '(' | '{' | '[' | '\u{2983}' => {
                        delim_depth += 1;
                        i += ch.len_utf8();
                        prev_ident = false;
                        continue;
                    }
                    ')' | '}' | ']' | '\u{2984}' => {
                        delim_depth = delim_depth.saturating_sub(1);
                        i += ch.len_utf8();
                        prev_ident = false;
                        continue;
                    }
                    ';' if delim_depth == 0 => {
                        pending_local_assign = 0;
                        i += 1;
                        prev_ident = false;
                        continue;
                    }
                    '\u{2190}' if delim_depth == 0 && pending_local_assign > 0 => {
                        pending_local_assign -= 1;
                        i += ch.len_utf8();
                        prev_ident = false;
                        continue;
                    }
                    '<' if delim_depth == 0
                        && pending_local_assign > 0
                        && i + 1 < bytes.len()
                        && bytes[i + 1] == b'-'
                        && !(i + 2 < bytes.len() && bytes[i + 2] == b'>') =>
                    {
                        pending_local_assign -= 1;
                        i += 2;
                        prev_ident = false;
                        continue;
                    }
                    ':' if delim_depth == 0 && i + 1 < bytes.len() && bytes[i + 1] == b'=' => {
                        if pending_local_assign > 0 {
                            pending_local_assign -= 1;
                            i += 2;
                            prev_ident = false;
                            continue;
                        }
                        return Some(i);
                    }
                    _ => {}
                }

                i += ch.len_utf8();
                prev_ident = is_ident_continue(ch);
            }
        }
    }

    None
}

/// Normalize a Lean declaration signature (everything up to `:=`) for tamper-resistant hashing.
pub fn normalize_signature(sig: &str) -> String {
    let cleaned = strip_lean_comments(sig);
    cleaned.split_whitespace().collect::<Vec<_>>().join(" ")
}

pub fn sha256_hex(input: &str) -> String {
    let mut hasher = Sha256::new();
    hasher.update(input.as_bytes());
    format!("{:x}", hasher.finalize())
}

#[derive(Debug, Clone)]
pub struct ParsedDeclaration {
    pub declaration_name: String,
    pub full_name: String,
    pub signature: String,
    pub signature_sha256: String,
    pub body: String,
    pub doc_comment: Option<String>,
    pub line_start: usize,
    pub line_end: usize,
}

#[derive(Debug, Clone)]
enum ScopeKind {
    Namespace(Vec<String>),
    Section(Option<String>),
}

fn line_indent(line: &str) -> usize {
    line.bytes().take_while(|&b| b == b' ' || b == b'\t').count()
}

fn close_scope(scope_stack: &mut Vec<ScopeKind>, closed_name: Option<&str>) {
    let Some(name) = closed_name else {
        scope_stack.pop();
        return;
    };

    // First check if a matching named section sits on the stack (searching top-down).
    if let Some(pos) = scope_stack
        .iter()
        .rposition(|s| matches!(s, ScopeKind::Section(Some(sec)) if sec == name))
    {
        scope_stack.truncate(pos);
        return;
    }

    // Otherwise close matching namespace suffix segments (supports `namespace A.B` + `end B`
    // as well as stacked `namespace A` / `namespace B` + `end A.B`).
    let mut rem: Vec<&str> = name.split('.').collect();
    let mut temp = scope_stack.clone();
    while !rem.is_empty() {
        let Some(top) = temp.last_mut() else {
            return;
        };
        match top {
            ScopeKind::Section(_) => {
                // Skip unclosed inner sections only if a matching outer namespace is found.
                temp.pop();
            }
            ScopeKind::Namespace(parts) => {
                if parts.len() >= rem.len()
                    && parts[parts.len() - rem.len()..]
                        .iter()
                        .map(String::as_str)
                        .eq(rem.iter().copied())
                {
                    let new_len = parts.len() - rem.len();
                    parts.truncate(new_len);
                    if parts.is_empty() {
                        temp.pop();
                    }
                    *scope_stack = temp;
                    return;
                } else if rem.len() > parts.len()
                    && rem[rem.len() - parts.len()..]
                        .iter()
                        .copied()
                        .eq(parts.iter().map(String::as_str))
                {
                    let new_rem_len = rem.len() - parts.len();
                    rem.truncate(new_rem_len);
                    temp.pop();
                } else {
                    return;
                }
            }
        }
    }
}

fn current_namespace_prefix(scope_stack: &[ScopeKind]) -> String {
    let mut parts: Vec<&str> = Vec::new();
    for scope in scope_stack {
        if let ScopeKind::Namespace(ns_parts) = scope {
            for p in ns_parts {
                parts.push(p.as_str());
            }
        }
    }
    parts.join(".")
}

/// Parse all `theorem` / `lemma` declarations from a Lean 4 file, preserving namespaces
/// and section scoping while ignoring commented-out declarations and scope commands.
pub fn parse_declarations(source: &str) -> Vec<ParsedDeclaration> {
    static NS_OPEN_RE: OnceLock<Regex> = OnceLock::new();
    static SEC_OPEN_RE: OnceLock<Regex> = OnceLock::new();
    static SCOPE_END_RE: OnceLock<Regex> = OnceLock::new();
    static DECL_START_RE: OnceLock<Regex> = OnceLock::new();
    static TOP_ITEM_RE: OnceLock<Regex> = OnceLock::new();

    let ns_open_re =
        NS_OPEN_RE.get_or_init(|| Regex::new(r"^\s*namespace\s+([A-Za-z0-9_.']+)\s*$").unwrap());
    let sec_open_re = SEC_OPEN_RE.get_or_init(|| {
        Regex::new(r"^\s*(?:noncomputable\s+)?section(?:\s+([A-Za-z0-9_.']+))?\s*$").unwrap()
    });
    let scope_end_re =
        SCOPE_END_RE.get_or_init(|| Regex::new(r"^\s*end(?:\s+([A-Za-z0-9_.']+))?\s*$").unwrap());
    let decl_start_re = DECL_START_RE.get_or_init(|| {
        Regex::new(
            r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable|unsafe|local|scoped)\s+)*(?:(theorem|lemma)\s+([A-Za-z0-9_.']+)|(example)\b)",
        )
        .unwrap()
    });
    let top_item_re = TOP_ITEM_RE.get_or_init(|| {
        Regex::new(
            r"^\s*(?:@\[|#|/--|(?:(?:private|protected|public|noncomputable|unsafe|partial|local|scoped)\s+)*(?:theorem|lemma|def|abbrev|structure|class|inductive|instance|axiom|opaque|example|namespace|end|section|variable|open|set_option|attribute|import|local|scoped|macro|macro_rules|elab|elab_rules|syntax|notation|infix|infixl|infixr|prefix|postfix|universe|mutual|export|deriving|builtin_initialize|initialize|run_cmd|run_meta)\b)",
        )
        .unwrap()
    });

    let norm_src = source.replace("\r\n", "\n");
    let stripped = strip_lean_comments(&norm_src);
    let orig_lines: Vec<&str> = norm_src.split('\n').collect();
    let stripped_lines: Vec<&str> = stripped.split('\n').collect();
    debug_assert_eq!(orig_lines.len(), stripped_lines.len());

    let mut scope_stack: Vec<ScopeKind> = Vec::new();
    let mut results = Vec::new();
    let mut example_ordinal: usize = 0;
    let mut i = 0;

    while i < orig_lines.len() {
        let sline = stripped_lines[i];

        if let Some(caps) = ns_open_re.captures(sline) {
            let parts = caps[1].split('.').map(str::to_string).collect();
            scope_stack.push(ScopeKind::Namespace(parts));
            i += 1;
            continue;
        }

        if let Some(caps) = sec_open_re.captures(sline) {
            let sec_name = caps.get(1).map(|m| m.as_str().to_string());
            scope_stack.push(ScopeKind::Section(sec_name));
            i += 1;
            continue;
        }

        if let Some(caps) = scope_end_re.captures(sline) {
            close_scope(&mut scope_stack, caps.get(1).map(|m| m.as_str()));
            i += 1;
            continue;
        }

        if let Some(caps) = decl_start_re.captures(sline) {
            let line_start = i + 1;
            let is_example = caps.get(3).is_some();
            let decl_name = if is_example {
                example_ordinal += 1;
                format!("__example_{}", example_ordinal)
            } else {
                caps[2].to_string()
            };
            let decl_indent = line_indent(orig_lines[i]);

            // Collect immediate preceding `/-- ... -/` doc comment if present.
            let doc_comment = extract_preceding_doc(&orig_lines, i);

            // Scan forward to find the end of this declaration block.
            let mut end_idx = i + 1;
            while end_idx < orig_lines.len() {
                let next_sline = stripped_lines[end_idx];
                let next_oline = orig_lines[end_idx];
                if !next_sline.trim().is_empty()
                    && line_indent(next_sline) <= decl_indent
                    && top_item_re.is_match(next_sline)
                {
                    break;
                }
                if line_indent(next_oline) <= decl_indent
                    && next_oline.trim_start().starts_with("/--")
                {
                    break;
                }
                end_idx += 1;
            }

            // Trim trailing blank lines from the declaration block.
            let mut trimmed_end = end_idx;
            while trimmed_end > i + 1 && orig_lines[trimmed_end - 1].trim().is_empty() {
                trimmed_end -= 1;
            }

            let block = orig_lines[i..trimmed_end].join("\n");
            let ns_prefix = current_namespace_prefix(&scope_stack);
            let full_name = if let Some(rooted) = decl_name.strip_prefix("_root_.") {
                rooted.to_string()
            } else if ns_prefix.is_empty() {
                decl_name.clone()
            } else {
                format!("{}.{}", ns_prefix, decl_name)
            };

            if let Some(assign_pos) = find_top_level_assign(&block) {
                let raw_sig = block[..assign_pos].trim().to_string();
                let body = block[assign_pos + 2..].to_string();
                let normalized = normalize_signature(&raw_sig);
                let sig_hash = sha256_hex(&normalized);

                results.push(ParsedDeclaration {
                    declaration_name: decl_name,
                    full_name,
                    signature: raw_sig,
                    signature_sha256: sig_hash,
                    body,
                    doc_comment,
                    line_start,
                    line_end: trimmed_end,
                });
            }

            i = end_idx;
            continue;
        }

        i += 1;
    }

    results
}

fn extract_preceding_doc(lines: &[&str], decl_idx: usize) -> Option<String> {
    if decl_idx == 0 {
        return None;
    }
    let mut j = decl_idx - 1;
    while j > 0 && lines[j].trim().is_empty() {
        j -= 1;
    }
    let trimmed = lines[j].trim();
    if !trimmed.ends_with("-/") {
        return None;
    }
    let end_doc = j;
    loop {
        let cur = lines[j].trim();
        if cur.starts_with("/--") {
            let raw = lines[j..=end_doc].join("\n");
            let cleaned = raw
                .trim()
                .trim_start_matches("/--")
                .trim_end_matches("-/")
                .trim()
                .to_string();
            return Some(cleaned);
        }
        // Stop at regular `/- ... -/` or module doc `/-! ... -/` comments,
        // and never walk back across an earlier comment closing `-/`.
        if cur.starts_with("/-") || (j < end_doc && cur.ends_with("-/")) {
            return None;
        }
        if j == 0 {
            return None;
        }
        j -= 1;
    }
}

/// Check if a Lean body contains a standalone `sorry` token outside comments.
pub fn body_contains_sorry(body: &str) -> bool {
    static SORRY_RE: OnceLock<Regex> = OnceLock::new();
    let cleaned = strip_lean_comments(body);
    let sorry_re = SORRY_RE.get_or_init(|| Regex::new(r"\bsorry\b").unwrap());
    sorry_re.is_match(&cleaned)
}

/// Convert a repo-relative `.lean` path into a Lean module name.
pub fn path_to_module_name(rel_path: &str) -> String {
    rel_path
        .replace('\\', "/")
        .trim_end_matches(".lean")
        .replace('/', ".")
}

/// Harvest all `sorry`-containing theorems/lemmas in a Lean 4 repository into `WorkUnit`s.
pub fn harvest_repo(project_id: &str, repo_root: &Path) -> Result<Vec<WorkUnit>> {
    let mut units = Vec::new();

    for entry in WalkDir::new(repo_root)
        .into_iter()
        .filter_entry(|e| {
            let name = e.file_name().to_string_lossy();
            name != ".git"
                && name != ".lake"
                && name != "build"
                && name != "target"
                && name != "Unused"
        })
        .filter_map(|e| e.ok())
    {
        if !entry.file_type().is_file() {
            continue;
        }
        let path = entry.path();
        if path.extension().and_then(|s| s.to_str()) != Some("lean") {
            continue;
        }
        let file_name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
        if file_name == "lakefile.lean" || file_name == "VerifyAudit.lean" {
            continue;
        }

        let rel_path = path
            .strip_prefix(repo_root)
            .with_context(|| format!("failed stripping prefix for {}", path.display()))?
            .to_string_lossy()
            .replace('\\', "/");

        let source = fs::read_to_string(path)
            .with_context(|| format!("failed reading {}", path.display()))?;
        let module_name = path_to_module_name(&rel_path);

        for decl in parse_declarations(&source) {
            if !body_contains_sorry(&decl.body) {
                continue;
            }

            let id_seed = format!("{}:{}:{}", project_id, rel_path, decl.full_name);
            let id = sha256_hex(&id_seed)[..12].to_string();

            // Heuristic difficulty points based on signature length
            let difficulty_points = match decl.signature.len() {
                0..=70 => 10,
                71..=140 => 20,
                _ => 35,
            };

            units.push(WorkUnit {
                id,
                project_id: project_id.to_string(),
                file_path: rel_path.clone(),
                module_name: module_name.clone(),
                declaration_name: decl.declaration_name,
                full_name: decl.full_name,
                signature: decl.signature,
                signature_sha256: decl.signature_sha256,
                doc_comment: decl.doc_comment,
                line_start: decl.line_start,
                line_end: decl.line_end,
                original_source: source.clone(),
                difficulty_points,
                status: UnitStatus::Open,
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
            });
        }
    }

    units.sort_by(|a, b| a.full_name.cmp(&b.full_name));
    Ok(units)
}

/// Generate a crisp TASK.md file for contributors running their own agent (`claude`, `codex`, `gemini`, `ollama`).
pub fn render_task_markdown(unit: &WorkUnit, repo_url: &str) -> String {
    let doc_section = unit
        .doc_comment
        .as_deref()
        .map(|d| format!("> {}\n\n", d))
        .unwrap_or_default();

    format!(
        "# Course Exercise `{id}`\n\n\
         **Theorem:** `{full_name}`\n\
         **File:** `{file_path}` (lines {line_start}–{line_end})\n\
         **Module:** `{module_name}`\n\
         **Points:** {points} pts\n\
         **Source Repo:** {repo_url}\n\n\
         {doc_section}\
         ## Locked Signature (DO NOT MODIFY)\n\
         ```lean\n\
         {signature}\n\
         ```\n\n\
         ## Rules\n\
         1. Replace `sorry` in `{declaration_name}` with a complete Lean 4 proof in `{file_path}`.\n\
         2. **Do not modify the theorem name or type signature** (hash `{sig_hash}` is strictly checked).\n\
         3. **No cheats:** `sorry`, `admit`, custom `axiom`, `unsafe`, `implemented_by`, `ofReduceBool`, and `trustCompiler` are automatically rejected.\n\
         4. You may use local `have` or `let` helper steps inside the proof body.\n\
         5. When done, run the verifier against `{id}`.\n",
        id = unit.id,
        full_name = unit.full_name,
        file_path = unit.file_path,
        line_start = unit.line_start,
        line_end = unit.line_end,
        module_name = unit.module_name,
        points = unit.difficulty_points,
        repo_url = repo_url,
        doc_section = doc_section,
        signature = unit.signature,
        declaration_name = unit.declaration_name,
        sig_hash = unit
            .signature_sha256
            .get(..16)
            .unwrap_or(unit.signature_sha256.as_str()),
    )
}

fn sanitize_md(s: &str) -> String {
    s.replace('\r', " ")
        .replace('\n', " ")
        .replace('|', "\\|")
        .replace('`', "'")
}

/// Render an upstream-maintainer-friendly **AI-Disclosure Batch PR Summary** in Markdown.
pub fn render_pr_disclosure_markdown(
    project: &Project,
    verified_units: &[WorkUnit],
    default_reviewer: Option<&str>,
) -> String {
    let mut sorted: Vec<&WorkUnit> = verified_units.iter().collect();
    sorted.sort_by(|a, b| {
        a.file_path
            .cmp(&b.file_path)
            .then_with(|| a.line_start.cmp(&b.line_start))
            .then_with(|| a.full_name.cmp(&b.full_name))
    });

    let mut by_file: BTreeMap<&str, Vec<&WorkUnit>> = BTreeMap::new();
    for unit in &sorted {
        by_file
            .entry(unit.file_path.as_str())
            .or_default()
            .push(*unit);
    }

    let normalized_default_reviewer = default_reviewer
        .map(str::trim)
        .filter(|s| !s.is_empty());

    let mut attested_reviewers: BTreeSet<String> = BTreeSet::new();
    let mut assisted_backends: BTreeSet<String> = BTreeSet::new();
    let mut has_unattested = sorted.is_empty() && normalized_default_reviewer.is_none();
    for unit in &sorted {
        let reviewer = unit
            .human_reviewer
            .as_deref()
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .or(normalized_default_reviewer);
        if let Some(r) = reviewer {
            attested_reviewers.insert(sanitize_md(r));
        } else {
            has_unattested = true;
        }
        if let Some(backend) = unit
            .backend_tag
            .as_deref()
            .map(str::trim)
            .filter(|s| !s.is_empty())
        {
            assisted_backends.insert(sanitize_md(backend));
        }
    }
    if sorted.is_empty() {
        if let Some(r) = normalized_default_reviewer {
            attested_reviewers.insert(sanitize_md(r));
        }
    }

    let all_docker_kernel = !sorted.is_empty()
        && sorted
            .iter()
            .all(|u| u.verification_mode == Some(VerificationMode::DockerKernel));
    let has_non_docker = sorted
        .iter()
        .any(|u| u.verification_mode != Some(VerificationMode::DockerKernel));

    let count = sorted.len();
    let lemma_word = if count == 1 { "lemma" } else { "lemmas" };
    let file_count = by_file.len();
    let file_word = if file_count == 1 { "file" } else { "files" };

    let project_name = sanitize_md(&project.name);
    let project_id = sanitize_md(&project.id);
    let repo_url = sanitize_md(&project.repo_url);
    let git_sha = sanitize_md(&project.git_sha);

    let mut out = String::new();
    out.push_str(&format!(
        "# Verified Batch Export: {} ({} kernel-verified {})\n\n",
        project_name, count, lemma_word
    ));

    if project.is_solutions_fork {
        out.push_str(
            "> **Solutions Fork Notice:** This repository is a standalone solutions fork with attribution to upstream. Do NOT open PRs against the upstream textbook repository.\n\n",
        );
    }

    if has_non_docker {
        out.push_str(
            "> **WARNING — Non-Docker-Kernel Units Included:** One or more units in this batch were NOT verified in an isolated zero-network Docker Lean 4 kernel container (`docker_kernel`). These units are **NOT ready for upstream PRs** until re-verified in `docker_kernel` mode.\n\n",
        );
    }

    out.push_str(&format!(
        "- **Project:** {} (`{}`)\n\
         - **Repository:** {}\n\
         - **Pinned Commit:** `{}`\n\
         - **Kernel-Verified Lemmas:** {} across {} {}\n\n",
        project_name, project_id, repo_url, git_sha, count, file_count, file_word
    ));

    out.push_str("## AI Assistance Disclosure\n\n");
    out.push_str(
        "Proofs in this export were verified via `lean4-course-verifier`.\n\
         Every lemma listed below was independently checked before staging:\n\
         - **Strict Span Lock:** All imports, helper definitions, instances, and the locked theorem signature (SHA-256) remained byte-identical outside the target proof body.\n",
    );
    if all_docker_kernel {
        out.push_str(
            "- **Zero-Network Lean 4 Kernel Compilation:** Each candidate file compiled cleanly in an isolated, zero-network Lean 4 verifier environment.\n",
        );
    } else if has_non_docker {
        out.push_str(
            "- **Verification Mode Warning:** Not all units passed isolated zero-network Docker kernel verification; re-verify all non-`docker_kernel` units before opening an upstream PR.\n",
        );
    }
    out.push_str(
        "- **`#print axioms` / Kernel Axiom Audit:** Every theorem was audited against the compiled Lean 4 kernel environment (`#print axioms` / `Lean.CollectAxioms`) to confirm no `sorryAx`, custom axioms, `Lean.trustCompiler`, or `Lean.ofReduceBool` were introduced.\n\
         - **License:** All contributions in this batch are submitted under the **Apache-2.0** license.\n\n",
    );

    out.push_str("## Human Reviewer & DCO Attestation\n\n");
    out.push_str(
        "Modeled on LLVM's AI Tool Policy: a human reviewer has personally read, understood, and \
         checked every proof in this batch and takes responsibility for its quality, correctness, \
         and licensing under the **Apache-2.0** license (Developer Certificate of Origin).\n\n",
    );
    for reviewer in &attested_reviewers {
        out.push_str(&format!("- `Signed-off-by: {}`\n", reviewer));
    }
    if has_unattested {
        out.push_str("- `Signed-off-by: <REQUIRED: Human Reviewer Name <email>>`\n");
    }
    for backend in &assisted_backends {
        out.push_str(&format!("- `Assisted-by: {}`\n", backend));
    }
    out.push('\n');

    out.push_str("## Verified Lemmas\n\n");
    if sorted.is_empty() {
        out.push_str("_No kernel-verified lemmas are currently staged for this project._\n\n");
    } else {
        out.push_str(
            "| Theorem | File | Contributor | Human Reviewer | AI Backend / Model | Kernel Axioms | Proof Lines | Compile Time | Review Note |\n\
             | --- | --- | --- | --- | --- | --- | --- | --- | --- |\n",
        );
        for unit in &sorted {
            let contributor = sanitize_md(unit.verified_by.as_deref().unwrap_or("unknown"));
            let human_reviewer = sanitize_md(
                unit.human_reviewer
                    .as_deref()
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                    .or(normalized_default_reviewer)
                    .unwrap_or("<REQUIRED: Human Reviewer Name <email>>"),
            );
            let backend = sanitize_md(unit.backend_tag.as_deref().unwrap_or("unspecified"));
            let axioms = if unit.verified_axioms.is_empty() {
                "none".to_string()
            } else {
                unit.verified_axioms
                    .iter()
                    .map(|a| format!("`{}`", sanitize_md(a)))
                    .collect::<Vec<_>>()
                    .join(", ")
            };
            let lines = unit
                .proof_lines
                .map(|n| n.to_string())
                .unwrap_or_else(|| "—".to_string());
            let compile_time = unit
                .compile_duration_ms
                .map(|ms| format!("{} ms", ms))
                .unwrap_or_else(|| "—".to_string());
            let review_note = match (unit.is_trivial, unit.needs_golfing) {
                (true, true) => "trivial, needs golfing",
                (true, false) => "trivial",
                (false, true) => "needs golfing",
                (false, false) => "clean",
            };
            out.push_str(&format!(
                "| `{}` | `{}` | {} | {} | `{}` | {} | {} | {} | {} |\n",
                sanitize_md(&unit.full_name),
                sanitize_md(&unit.file_path),
                contributor,
                human_reviewer,
                backend,
                axioms,
                lines,
                compile_time,
                review_note
            ));
        }
        out.push('\n');
    }

    out.push_str("## Reviewer Checklist (Grouped by File)\n\n");
    if by_file.is_empty() {
        out.push_str("_No files modified._\n");
    } else {
        for (file_path, units) in by_file {
            out.push_str(&format!("### `{}`\n\n", sanitize_md(file_path)));
            for unit in units {
                let contributor = sanitize_md(unit.verified_by.as_deref().unwrap_or("unknown"));
                let backend = sanitize_md(unit.backend_tag.as_deref().unwrap_or("unspecified"));
                let review_note = match (unit.is_trivial, unit.needs_golfing) {
                    (true, true) => "trivial, needs golfing",
                    (true, false) => "trivial",
                    (false, true) => "needs golfing",
                    (false, false) => "clean",
                };
                let lines = unit
                    .proof_lines
                    .map(|n| format!("{} lines", n))
                    .unwrap_or_else(|| "unknown lines".to_string());
                out.push_str(&format!(
                    "- [ ] `{}` (lines {}–{}) — {} via `{}` ({}, {})\n",
                    sanitize_md(&unit.full_name),
                    unit.line_start,
                    unit.line_end,
                    contributor,
                    backend,
                    lines,
                    review_note
                ));
            }
            out.push('\n');
        }
    }

    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::models::VerificationMode;

    #[test]
    fn renders_pr_disclosure_markdown_with_axioms_dco_and_solutions_fork_notice() {
        let project = Project {
            id: "sample-lean-v01".to_string(),
            name: "Lean 4 Course Sandbox".to_string(),
            description: "Sample project".to_string(),
            repo_url: "https://github.com/example/sample-lean".to_string(),
            local_repo_path: "./sample-lean-repo".to_string(),
            git_sha: "abc1234".to_string(),
            docker_image: "lean4-course-verifier:v0.1".to_string(),
            cache_host_path: None,
            is_solutions_fork: true,
            max_compile_ms: Some(30_000),
        };

        let unit_clean = WorkUnit {
            id: "unit001".to_string(),
            project_id: project.id.clone(),
            file_path: "SampleCourse/Logic.lean".to_string(),
            module_name: "SampleCourse.Logic".to_string(),
            declaration_name: "contrapositive_mp".to_string(),
            full_name: "SampleCourse.Logic.contrapositive_mp".to_string(),
            signature: "theorem contrapositive_mp {P Q : Prop} (h : P → Q) : ¬Q → ¬P".to_string(),
            signature_sha256: "0123456789abcdef0123456789abcdef".to_string(),
            doc_comment: None,
            line_start: 10,
            line_end: 12,
            original_source: String::new(),
            difficulty_points: 10,
            status: UnitStatus::Verified,
            lease: None,
            verified_by: Some("alice".to_string()),
            verified_at: None,
            verified_proof: Some("by intro hnq hp; exact hnq (h hp)".to_string()),
            proof_lines: Some(3),
            needs_golfing: false,
            verification_mode: Some(VerificationMode::DockerKernel),
            backend_tag: Some("claude-code".to_string()),
            verified_axioms: vec!["propext".to_string(), "Classical.choice".to_string()],
            merged_at: None,
            merged_pr_url: None,
            human_reviewer: Some("Alice Reviewer <alice@example.com>".to_string()),
            compile_duration_ms: Some(1420),
            is_trivial: false,
        };

        let unit_golf = WorkUnit {
            id: "unit002".to_string(),
            project_id: project.id.clone(),
            file_path: "SampleCourse/Arithmetic.lean".to_string(),
            module_name: "SampleCourse.Arithmetic".to_string(),
            declaration_name: "two_mul_sumFirst".to_string(),
            full_name: "SampleCourse.Arithmetic.two_mul_sumFirst".to_string(),
            signature: "theorem two_mul_sumFirst (n : Nat) : 2 * sumFirst n = n * (n + 1)"
                .to_string(),
            signature_sha256: "fedcba9876543210fedcba9876543210".to_string(),
            doc_comment: None,
            line_start: 20,
            line_end: 22,
            original_source: String::new(),
            difficulty_points: 20,
            status: UnitStatus::Verified,
            lease: None,
            verified_by: Some("bob".to_string()),
            verified_at: None,
            verified_proof: Some("by induction n <;> omega".to_string()),
            proof_lines: Some(92),
            needs_golfing: true,
            verification_mode: Some(VerificationMode::DockerKernel),
            backend_tag: Some("ollama:qwen2.5-coder:32b".to_string()),
            verified_axioms: vec!["propext".to_string()],
            merged_at: None,
            merged_pr_url: None,
            human_reviewer: None,
            compile_duration_ms: Some(4890),
            is_trivial: false,
        };

        let task_md = render_task_markdown(&unit_clean, &project.repo_url);
        assert!(task_md.contains("# Course Exercise `unit001`"));
        assert!(task_md.contains("run the verifier against `unit001`"));
        assert!(task_md.contains("local `have` or `let` helper steps inside the proof body"));
        assert!(!task_md.contains("above the theorem"));

        let md = render_pr_disclosure_markdown(&project, &[unit_clean.clone(), unit_golf.clone()], None);

        assert!(md.contains("# Verified Batch Export: Lean 4 Course Sandbox"));
        assert!(md.contains(
            "> **Solutions Fork Notice:** This repository is a standalone solutions fork with attribution to upstream. Do NOT open PRs against the upstream textbook repository."
        ));
        assert!(md.contains("verified via `lean4-course-verifier`"));
        assert!(md.contains("2 kernel-verified lemmas"));
        assert!(md.contains("## AI Assistance Disclosure"));
        assert!(md.contains("## Human Reviewer & DCO Attestation"));
        assert!(md.contains("LLVM's AI Tool Policy"));
        assert!(md.contains("Signed-off-by: Alice Reviewer <alice@example.com>"));
        assert!(md.contains("Signed-off-by: <REQUIRED: Human Reviewer Name <email>>"));
        assert!(md.contains("Assisted-by: claude-code"));
        assert!(md.contains("Assisted-by: ollama:qwen2.5-coder:32b"));
        assert!(md.contains("Strict Span Lock"));
        assert!(md.contains("zero-network Lean 4"));
        assert!(md.contains("`#print axioms`"));
        assert!(md.contains("Apache-2.0"));
        assert!(md.contains(
            "| Theorem | File | Contributor | Human Reviewer | AI Backend / Model | Kernel Axioms | Proof Lines | Compile Time | Review Note |"
        ));
        assert!(md.contains("1420 ms"));
        assert!(md.contains("4890 ms"));
        assert!(md.contains("`claude-code`"));
        assert!(md.contains("`ollama:qwen2.5-coder:32b`"));
        assert!(md.contains("`propext`, `Classical.choice`"));
        assert!(md.contains("needs golfing"));
        assert!(md.contains("| clean |"));
        assert!(md.contains("### `SampleCourse/Arithmetic.lean`"));
        assert!(md.contains("### `SampleCourse/Logic.lean`"));
        assert!(md.contains("- [ ] `SampleCourse.Arithmetic.two_mul_sumFirst`"));
        assert!(md.contains("- [ ] `SampleCourse.Logic.contrapositive_mp`"));

        // When default_reviewer is supplied and is_solutions_fork is false:
        let mut upstream_project = project;
        upstream_project.is_solutions_fork = false;
        let md_default = render_pr_disclosure_markdown(
            &upstream_project,
            &[unit_clean.clone(), unit_golf.clone()],
            Some("Maintainer Lead <lead@example.com>"),
        );
        assert!(!md_default.contains("Solutions Fork Notice"));
        assert!(md_default.contains("Signed-off-by: Alice Reviewer <alice@example.com>"));
        assert!(md_default.contains("Signed-off-by: Maintainer Lead <lead@example.com>"));
        assert!(!md_default.contains("<REQUIRED: Human Reviewer Name <email>>"));

        // Non-DockerKernel units must NOT attest zero-network kernel compilation and MUST warn;
        // table cells and trailers must sanitize `|`, `` ` ``, `\r`, `\n`.
        let mut precheck_unit = unit_clean;
        precheck_unit.verification_mode = Some(VerificationMode::PrecheckOnly);
        precheck_unit.verified_by = Some("mallory|evil`user\nSigned-off-by: Fake".to_string());
        precheck_unit.backend_tag = Some("evil`model\r\n|injected".to_string());
        precheck_unit.human_reviewer = Some("Rev`1\nSigned-off-by: Spoof".to_string());
        let md_warn = render_pr_disclosure_markdown(&upstream_project, &[precheck_unit], None);
        assert!(!md_warn.contains("Zero-Network Lean 4 Kernel Compilation"));
        assert!(md_warn.contains("NOT ready for upstream PRs"));
        assert!(!md_warn.contains("\nSigned-off-by: Fake"));
        assert!(!md_warn.contains("\nSigned-off-by: Spoof"));
        assert!(md_warn.contains("mallory\\|evil'user Signed-off-by: Fake"));
        assert!(md_warn.contains("- `Assisted-by: evil'model  \\|injected`"));
    }

    #[test]
    fn strip_lean_comments_preserves_guillemets_and_char_literals() {
        let guillemet_line = "by\n  let «--» := 0; sorry";
        let stripped = strip_lean_comments(guillemet_line);
        assert!(stripped.contains("«--»"));
        assert!(stripped.contains("sorry"));

        let guillemet_block = "by\n  let «/-» := 0\n  macro_rules | x => x";
        let stripped_block = strip_lean_comments(guillemet_block);
        assert!(stripped_block.contains("«/-»"));
        assert!(stripped_block.contains("macro_rules"));

        let char_quote = "by\n  let c := '\"'; sorry -- trailing comment";
        let stripped_char = strip_lean_comments(char_quote);
        assert!(stripped_char.contains("'\"'"));
        assert!(stripped_char.contains("sorry"));
        assert!(!stripped_char.contains("trailing comment"));

        let escaped_char = "by\n  let a := '\\''; let b := '\"'; sorry";
        let stripped_esc = strip_lean_comments(escaped_char);
        assert!(stripped_esc.contains("sorry"));

        // Block comment between tokens must not glue adjacent identifiers.
        let glued = "by/-comment-/sorry";
        let stripped_glued = strip_lean_comments(glued);
        assert!(body_contains_sorry(&stripped_glued));
    }

    #[test]
    fn find_top_level_assign_skips_default_args_comments_strings_and_guillemets() {
        let decl = "theorem evil (n : Nat := 0) {s : String := \":=\"} (c : Char := '\"') («:=» : Nat) :\n  -- fake := in comment\n  /- nested /- := -/ -/\n  False := by\n  sorry";
        let pos = find_top_level_assign(decl).expect("must find top-level :=");
        assert_eq!(&decl[pos..], ":= by\n  sorry");
    }

    #[test]
    fn parse_declarations_preserves_namespaces_across_sections_and_ignores_comments() {
        let src = r#"
/-
namespace FakeCommented
theorem ghost : True := by sorry
-/
namespace Outer.Inner -- trailing comment

section Helper
theorem inside_section : True := by
  sorry
end

theorem after_section : True := by
  sorry

end Inner -- closes only Inner

/-- earlier doc -/
/- regular comment
   not a doc comment -/
theorem in_outer_only : True := by
  sorry

@[simp]
theorem with_attr : True := by
  sorry

end Outer
"#;
        let decls = parse_declarations(src);
        let names: Vec<&str> = decls.iter().map(|d| d.full_name.as_str()).collect();
        assert_eq!(
            names,
            vec![
                "Outer.Inner.inside_section",
                "Outer.Inner.after_section",
                "Outer.in_outer_only",
                "Outer.with_attr",
            ]
        );
        // `in_outer_only` is preceded by a regular `/- ... -/` comment, NOT `/-- earlier doc -/`.
        let outer_only = decls
            .iter()
            .find(|d| d.full_name == "Outer.in_outer_only")
            .unwrap();
        assert_eq!(outer_only.doc_comment, None);
        // `in_outer_only`'s block must stop before `@[simp]`.
        assert!(!outer_only.body.contains("@[simp]"));
    }

    #[test]
    fn strip_lean_comments_handles_raw_and_interpolated_strings() {
        // C2a: raw string `r#"\"#` does NOT treat `\` as escaping `"`, so `-- " /-` is a line comment
        // and `sorry` on the next line MUST NOT be hidden as a block comment!
        let raw_bypass = "by\n  let _ := r#\"\\\"# -- \" /-\n  sorry\n  -- -/";
        let stripped_raw = strip_lean_comments(raw_bypass);
        assert!(
            body_contains_sorry(&stripped_raw),
            "raw string bypass hid sorry: {:?}",
            stripped_raw
        );

        // Multi-hash raw string `r##" ... "# ... "##`
        let raw_two = "by\n  let _ := r##\"contains \"# and -- not comment\"##\n  sorry";
        let stripped_two = strip_lean_comments(raw_two);
        assert!(stripped_two.contains("not comment"));
        assert!(body_contains_sorry(&stripped_two));

        // C2b: interpolated string `s!"{'"'}"` with char literal inside `{...}` MUST NOT desync
        // the string lexer and hide `sorry` in a fake block comment!
        let interp_bypass = "by\n  let _ := s!\"{'\"'}\" -- \" /-\n  sorry";
        let stripped_interp = strip_lean_comments(interp_bypass);
        assert!(
            body_contains_sorry(&stripped_interp),
            "interpolated string bypass hid sorry: {:?}",
            stripped_interp
        );

        // Nested braces, nested interpolated strings, and comments inside `{...}`
        let nested_interp =
            "by\n  let _ := s!\"{s!\"inner {/- comment } -/ '\"'}\"}\" -- \" /-\n  sorry";
        let stripped_nested = strip_lean_comments(nested_interp);
        assert!(body_contains_sorry(&stripped_nested));
    }

    #[test]
    fn find_top_level_assign_handles_let_have_raw_and_interp_strings_in_signature() {
        let let_sig = "theorem foo (n : Nat) : let m := n + 1; m > n := by sorry";
        let pos = find_top_level_assign(let_sig).expect("must find theorem :=");
        assert_eq!(&let_sig[pos..], ":= by sorry");

        let multiline_let_have = "theorem bar (n : Nat) :\n  let m := n + 1\n  have h : m > n := Nat.lt_succ_self n\n  m > 0 := by\n  sorry";
        let pos2 = find_top_level_assign(multiline_let_have).expect("must find theorem :=");
        assert_eq!(&multiline_let_have[pos2..], ":= by\n  sorry");

        let raw_and_interp_sig =
            "theorem baz : r#\"\\\"# = s!\"{'\"'}\" && r##\":=\"## = \"\" := by sorry";
        let pos3 = find_top_level_assign(raw_and_interp_sig).expect("must find theorem :=");
        assert_eq!(&raw_and_interp_sig[pos3..], ":= by sorry");
    }

    #[test]
    fn render_task_markdown_handles_short_signature_hash_safely() {
        let unit = WorkUnit {
            id: "u1".to_string(),
            project_id: "p1".to_string(),
            file_path: "A.lean".to_string(),
            module_name: "A".to_string(),
            declaration_name: "t".to_string(),
            full_name: "t".to_string(),
            signature: "theorem t : True".to_string(),
            signature_sha256: "short".to_string(),
            doc_comment: None,
            line_start: 1,
            line_end: 2,
            original_source: String::new(),
            difficulty_points: 10,
            status: UnitStatus::Open,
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
        let md = render_task_markdown(&unit, "https://example.com/repo");
        assert!(md.contains("hash `short`"));
    }

    #[test]
    fn harvests_anonymous_examples_and_handles_root_namespace() {
        let src = r#"
namespace Course.Week1

example : True := by
  sorry

theorem _root_.Nat.custom_lemma (n : Nat) : n = n := by
  sorry

end Course.Week1
"#;
        let decls = parse_declarations(src);
        assert_eq!(decls.len(), 2);
        assert_eq!(decls[0].declaration_name, "__example_1");
        assert_eq!(decls[0].full_name, "Course.Week1.__example_1");
        assert_eq!(decls[1].declaration_name, "_root_.Nat.custom_lemma");
        assert_eq!(decls[1].full_name, "Nat.custom_lemma");
    }

    #[test]
    fn example_ordinal_names_survive_multiline_proof_line_shifts() {
        let stencil = r#"
namespace Week1

-- comment mentioning example should not count
example : True := by
  sorry

example (n : Nat) : n = n := by
  sorry

example (a b : Nat) : a + b = b + a := by
  sorry

end Week1
"#;
        // Fill example 1 with a 5-line proof, shifting examples 2 and 3 down by 4 lines.
        let filled = r#"
namespace Week1

-- comment mentioning example should not count
example : True := by
  have h1 : True := trivial
  have h2 : True := h1
  have h3 : True := h2
  have h4 : True := h3
  exact h4

example (n : Nat) : n = n := by
  sorry

example (a b : Nat) : a + b = b + a := by
  sorry

end Week1
"#;
        let base_decls = parse_declarations(stencil);
        let cand_decls = parse_declarations(filled);
        assert_eq!(base_decls.len(), 3);
        assert_eq!(cand_decls.len(), 3);
        // Line numbers shifted for examples 2 & 3, yet synthetic ordinal names stay identical!
        assert!(cand_decls[1].line_start > base_decls[1].line_start);
        assert!(cand_decls[2].line_start > base_decls[2].line_start);
        assert_eq!(base_decls[0].full_name, "Week1.__example_1");
        assert_eq!(cand_decls[0].full_name, "Week1.__example_1");
        assert_eq!(base_decls[1].full_name, "Week1.__example_2");
        assert_eq!(cand_decls[1].full_name, "Week1.__example_2");
        assert_eq!(base_decls[2].full_name, "Week1.__example_3");
        assert_eq!(cand_decls[2].full_name, "Week1.__example_3");
    }
}
