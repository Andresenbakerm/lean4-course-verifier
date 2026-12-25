#!/usr/bin/env bash
set -euo pipefail

# Zero-network, read-only rootfs, unprivileged (UID 10001) verifier for teorth/analysis (UCLA)
# using /cache:ro. Symlinks read-only `.lake/packages` (Mathlib) and copies only Analysis files
# into /tmp.
# Expected inputs:
#   candidate Lean source via stdin (or /submission/candidate.lean)
#   TARGET_FILE       (e.g. Analysis/Section_2_1.lean)
#   MODULE_NAME       (e.g. Analysis.Section_2_1)
#   DECLARATION_NAME  (e.g. Chapter2.Nat.add_zero)
#   AUDIT_NONCE       (optional per-run nonce for output framing)
#   MAX_COMPILE_SEC   (optional compile timeout in seconds; default 90)

export ELAN_HOME=/cache/elan
export PATH="/cache/elan/bin:${PATH}"

TARGET_FILE="${TARGET_FILE:-}"
MODULE_NAME="${MODULE_NAME:-}"
DECLARATION_NAME="${DECLARATION_NAME:-}"
AUDIT_NONCE="${AUDIT_NONCE:-default}"
MAX_COMPILE_SEC="${MAX_COMPILE_SEC:-90}"

TARGET_RE='^[A-Za-z0-9_./-]+\.lean$'
MOD_RE="^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*$"
DECL_RE="^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z0-9_']+)*$"
NONCE_RE='^[A-Za-z0-9_-]+$'

# Strict input validation before touching filesystem or invoking Lean
if [[ -z "$TARGET_FILE" || "$TARGET_FILE" == /* || "$TARGET_FILE" == *".."* ]]; then
  echo "ERROR: invalid TARGET_FILE" >&2
  exit 2
fi
if [[ ! "$TARGET_FILE" =~ $TARGET_RE ]]; then
  echo "ERROR: TARGET_FILE contains disallowed characters or extension" >&2
  exit 2
fi
TARGET_BASE=$(basename "$TARGET_FILE")
if [[ "$TARGET_BASE" == "lakefile.lean" || "$TARGET_BASE" == "VerifyAudit.lean" ]]; then
  echo "ERROR: reserved TARGET_FILE rejected" >&2
  exit 2
fi
if [[ ! "$MODULE_NAME" =~ $MOD_RE ]]; then
  echo "ERROR: invalid MODULE_NAME" >&2
  exit 2
fi
if [[ ! "$DECLARATION_NAME" =~ $DECL_RE ]]; then
  echo "ERROR: invalid DECLARATION_NAME" >&2
  exit 2
fi
if [[ ! "$AUDIT_NONCE" =~ $NONCE_RE ]]; then
  echo "ERROR: invalid AUDIT_NONCE" >&2
  exit 2
fi
if [[ ! "$MAX_COMPILE_SEC" =~ ^[0-9]+$ ]] || (( MAX_COMPILE_SEC < 1 || MAX_COMPILE_SEC > 600 )); then
  MAX_COMPILE_SEC=90
fi

if [[ ! -d /cache/repo/.lake/packages ]]; then
  echo "ERROR: Tao Analysis cache not initialized at /cache/repo (run init-cache.sh first)" >&2
  exit 2
fi

export HOME="/tmp/verify-home"
mkdir -p "$HOME"
git config --global --add safe.directory '*'

WORKDIR="/tmp/verify-tao"
rm -rf "$WORKDIR"
mkdir -p "$WORKDIR/.lake"

cp -p --no-preserve=ownership /cache/repo/lean-toolchain "$WORKDIR/lean-toolchain"
cp -p --no-preserve=ownership /cache/repo/lakefile.lean "$WORKDIR/lakefile.lean" 2>/dev/null \
  || cp -p --no-preserve=ownership /cache/repo/lakefile.toml "$WORKDIR/lakefile.toml"
cp -p --no-preserve=ownership /cache/repo/lake-manifest.json "$WORKDIR/lake-manifest.json"
cp -p --no-preserve=ownership /cache/repo/Analysis.lean "$WORKDIR/Analysis.lean"
cp -rp --no-preserve=ownership /cache/repo/Analysis "$WORKDIR/Analysis"
if [[ -d /cache/repo/.lake/build ]]; then
  cp -rp --no-preserve=ownership /cache/repo/.lake/build "$WORKDIR/.lake/build"
fi
if [[ -f /cache/repo/.lake/lakefile.olean ]]; then
  cp -p --no-preserve=ownership /cache/repo/.lake/lakefile.olean "$WORKDIR/.lake/lakefile.olean"
fi
if [[ -f /cache/repo/.lake/lakefile.olean.trace ]]; then
  cp -p --no-preserve=ownership /cache/repo/.lake/lakefile.olean.trace "$WORKDIR/.lake/lakefile.olean.trace"
fi
chmod -R u+w "$WORKDIR"
ln -s /cache/repo/.lake/packages "$WORKDIR/.lake/packages"

# Capture LEAN_PREFIX and BASE_LEAN_PATH from the clean read-only baseline BEFORE writing
# or compiling any untrusted candidate code (`lake env` is NEVER invoked in $WORKDIR afterwards).
LEAN_PREFIX=$(cd /cache/repo && env -u AUDIT_NONCE lake env lean --print-prefix 2>/dev/null || true)
BASE_LEAN_PATH=$(cd /cache/repo && env -u AUDIT_NONCE lake env printenv LEAN_PATH 2>/dev/null || true)
if [[ -z "$LEAN_PREFIX" || -z "$BASE_LEAN_PATH" ]]; then
  LEAN_PREFIX=$(cd "$WORKDIR" && env -u AUDIT_NONCE lake env lean --print-prefix 2>/dev/null || true)
  RAW_LEAN_PATH=$(cd "$WORKDIR" && env -u AUDIT_NONCE lake env printenv LEAN_PATH 2>/dev/null || true)
  BASE_LEAN_PATH="${RAW_LEAN_PATH//$WORKDIR/\/cache\/repo}"
fi
if [[ -z "$LEAN_PREFIX" || ! -x "$LEAN_PREFIX/bin/lean" ]]; then
  echo "ERROR: failed to resolve LEAN_PREFIX from /cache/repo" >&2
  exit 2
fi

TARGET_DIR=$(dirname "$WORKDIR/$TARGET_FILE")
if [[ ! -d "$TARGET_DIR" ]]; then
  echo "ERROR: target directory does not exist in Tao Analysis repo" >&2
  exit 2
fi
RESOLVED_DIR=$(realpath -e "$TARGET_DIR")
RESOLVED_TARGET=$(realpath -m "$WORKDIR/$TARGET_FILE")
if [[ "$RESOLVED_DIR" != "$WORKDIR" && "$RESOLVED_DIR" != "$WORKDIR/"* ]]; then
  echo "ERROR: target directory escapes WORKDIR" >&2
  exit 2
fi
if [[ "$RESOLVED_TARGET" != "$WORKDIR/"* || -L "$WORKDIR/$TARGET_FILE" ]]; then
  echo "ERROR: TARGET_FILE escapes WORKDIR or is a symlink" >&2
  exit 2
fi

if [[ -f /submission/candidate.lean ]]; then
  cp --no-preserve=ownership /submission/candidate.lean "$WORKDIR/$TARGET_FILE"
else
  cat > "$WORKDIR/$TARGET_FILE"
fi

if [[ ! -s "$WORKDIR/$TARGET_FILE" ]]; then
  echo "ERROR: empty candidate Lean source" >&2
  exit 2
fi

cd "$WORKDIR"

MOD_REL_BASE="${MODULE_NAME//./\/}"
MOD_REL_OLEAN="${MOD_REL_BASE}.olean"
MOD_REL_DIR=$(dirname "$MOD_REL_OLEAN")

BASE_LIB_DIR=""
if [[ -f "/cache/repo/.lake/build/lib/lean/$MOD_REL_OLEAN" ]]; then
  BASE_LIB_DIR="/cache/repo/.lake/build/lib/lean"
elif [[ -f "/cache/repo/.lake/build/lib/$MOD_REL_OLEAN" ]]; then
  BASE_LIB_DIR="/cache/repo/.lake/build/lib"
else
  echo "=== BASELINE_OLEAN_MISSING ==="
  echo "Expected baseline .olean at /cache/repo/.lake/build/lib[/lean]/$MOD_REL_OLEAN"
  exit 1
fi
BASE_OLEAN_PATH="$BASE_LIB_DIR/$MOD_REL_OLEAN"

# 1. Compile target Analysis module cleanly offline (measured compile time, AUDIT_NONCE hidden)
COMPILE_START_MS=$(date +%s%3N)
set +e
BUILD_OUT=$(env -u AUDIT_NONCE timeout "$MAX_COMPILE_SEC" lake build --offline "$MODULE_NAME" 2>&1)
BUILD_RC=$?
set -e
COMPILE_END_MS=$(date +%s%3N)
COMPILE_MS=$((COMPILE_END_MS - COMPILE_START_MS))

if [[ "$BUILD_RC" -eq 124 ]]; then
  echo "=== BUILD_TIMEOUT ==="
  echo "lake build --offline exceeded ${MAX_COMPILE_SEC}s hard timeout."
  echo "$BUILD_OUT"
  exit 124
elif [[ "$BUILD_RC" -ne 0 ]]; then
  echo "=== BUILD_FAILED ==="
  echo "$BUILD_OUT"
  exit 1
fi

# 2. Isolate ONLY the single compiled target `.olean` (plus `.olean.server`/`.olean.private`)
#    into a clean staging directory outside $WORKDIR.
CAND_LIB_DIR=""
if [[ -f "$WORKDIR/.lake/build/lib/lean/$MOD_REL_OLEAN" ]]; then
  CAND_LIB_DIR="$WORKDIR/.lake/build/lib/lean"
elif [[ -f "$WORKDIR/.lake/build/lib/$MOD_REL_OLEAN" ]]; then
  CAND_LIB_DIR="$WORKDIR/.lake/build/lib"
else
  echo "=== CANDIDATE_OLEAN_MISSING ==="
  echo "Expected compiled candidate .olean at $WORKDIR/.lake/build/lib[/lean]/$MOD_REL_OLEAN"
  exit 1
fi

if [[ -L "$CAND_LIB_DIR/$MOD_REL_OLEAN" ]]; then
  echo "=== CANDIDATE_OLEAN_SYMLINK ==="
  echo "Refusing symlinked candidate .olean"
  exit 1
fi

CAND_STAGE_DIR="/tmp/audit-cand-lib"
rm -rf "$CAND_STAGE_DIR"
mkdir -p "$CAND_STAGE_DIR"
# Symlink sibling modules from the untouched read-only baseline so Lean's package root
# lookup resolves sibling imports (e.g. Analysis.Section_2_1 when auditing Section_2_2)
# while isolating ONLY the single target candidate `.olean`.
cp -rs "$BASE_LIB_DIR/." "$CAND_STAGE_DIR/"
mkdir -p "$CAND_STAGE_DIR/$MOD_REL_DIR"
rm -f "$CAND_STAGE_DIR/$MOD_REL_OLEAN" \
      "$CAND_STAGE_DIR/${MOD_REL_BASE}.olean.server" \
      "$CAND_STAGE_DIR/${MOD_REL_BASE}.olean.private"
cp --no-preserve=ownership "$CAND_LIB_DIR/$MOD_REL_OLEAN" "$CAND_STAGE_DIR/$MOD_REL_OLEAN"
for extra_ext in olean.server olean.private; do
  if [[ -f "$CAND_LIB_DIR/${MOD_REL_BASE}.${extra_ext}" && ! -L "$CAND_LIB_DIR/${MOD_REL_BASE}.${extra_ext}" ]]; then
    cp --no-preserve=ownership "$CAND_LIB_DIR/${MOD_REL_BASE}.${extra_ext}" "$CAND_STAGE_DIR/${MOD_REL_BASE}.${extra_ext}"
  fi
done

AUDIT_LEAN_PATH="${LEAN_PREFIX}/lib/lean:${CAND_STAGE_DIR}:${BASE_LEAN_PATH}"

# 3. Optional full-Mathlib kernel replay (`RUN_LEANCHECKER=1` for batch-PR final gate;
#    off by default for interactive Mathlib submissions since replaying 6k+ Mathlib modules takes ~14m on 2 CPUs)
CHECKER_OUT=""
if [[ "${RUN_LEANCHECKER:-0}" == "1" ]]; then
  if [[ -x "$LEAN_PREFIX/bin/leanchecker" ]]; then
    if ! CHECKER_OUT=$(env -u AUDIT_NONCE LEAN_PATH="$AUDIT_LEAN_PATH" "$LEAN_PREFIX/bin/leanchecker" "$MODULE_NAME" 2>&1); then
      echo "=== LEANCHECKER_FAILED ==="
      echo "$CHECKER_OUT"
      exit 1
    fi
  fi
fi

# 4. Kernel-level `.olean` audit (OUTSIDE $WORKDIR, sysroot FIRST in LEAN_PATH):
#    - Reads single baseline `.olean` and candidate `.olean` via `Lean.readModuleData` (<5ms, <1MB RAM, zero Mathlib double-import)
#    - Rejects dropped baseline declarations or unexpected added top-level declarations
#    - Loads candidate via `Lean.importModules`, verifies `.thmInfo`, exact `levelParams` & `Lean.Expr.equal`
#    - Collects transitive axioms via stable public `Lean.collectAxioms` (compatible with Lean v4.15..v4.36+)
AUDIT_SCRIPT_DIR="/tmp/audit-script"
rm -rf "$AUDIT_SCRIPT_DIR"
mkdir -p "$AUDIT_SCRIPT_DIR"

cat > "$AUDIT_SCRIPT_DIR/VerifyAudit.lean" <<EOF
import Lean

private def mkName (s : String) : Lean.Name :=
  (s.splitOn ".").foldl Lean.Name.str .anonymous

private def nameStartsWith (n : Lean.Name) (pfx : String) : Bool :=
  match n with
  | .anonymous => false
  | .str .anonymous s => s == pfx
  | .str p _ => nameStartsWith p pfx
  | .num p _ => nameStartsWith p pfx

private def lastStrComponent (n : Lean.Name) : String :=
  match n with
  | .str _ s => s
  | .num p _ => lastStrComponent p
  | .anonymous => ""

private def isPrivateOrAux (n : Lean.Name) : Bool :=
  if nameStartsWith n "_private" then
    true
  else
    let last := lastStrComponent n
    let s := n.toString
    last.startsWith "_cstage"
      || last.startsWith "match_"
      || last.startsWith "proof_"
      || last.startsWith "_proof_"
      || last.startsWith "_eq_"
      || s.startsWith "_cstage"

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let modName : Lean.Name := mkName "${MODULE_NAME}"
  let declName : Lean.Name := mkName "${DECLARATION_NAME}"
  let (baseMod, _baseReg) ← Lean.readModuleData (System.FilePath.mk "${BASE_OLEAN_PATH}")
  let (candMod, _candReg) ← Lean.readModuleData (System.FilePath.mk "${CAND_STAGE_DIR}/${MOD_REL_OLEAN}")
  let mut baseInfoOpt : Option Lean.ConstantInfo := none
  for (n, c) in baseMod.constNames.zip baseMod.constants do
    if n == declName then
      baseInfoOpt := some c
  let some baseInfo := baseInfoOpt
    | do
        IO.println s!"KERNEL_AUDIT_ERR missing_base_decl={declName}"
        IO.Process.exit 1
  for n in baseMod.constNames do
    if !isPrivateOrAux n && !candMod.constNames.contains n then
      IO.println s!"KERNEL_AUDIT_ERR dropped_decl={n}"
      IO.Process.exit 1
  for n in candMod.constNames do
    if n != declName && !isPrivateOrAux n && !baseMod.constNames.contains n then
      IO.println s!"KERNEL_AUDIT_ERR unexpected_decl={n}"
      IO.Process.exit 1
  if !candMod.constNames.contains declName then
    IO.println s!"KERNEL_AUDIT_ERR missing_cand_module_decl={declName}"
    IO.Process.exit 1
  let candEnv ← Lean.importModules #[{ module := modName }] {}
  let some candInfo := candEnv.find? declName
    | do
        IO.println s!"KERNEL_AUDIT_ERR missing_decl={declName}"
        IO.Process.exit 1
  match baseInfo, candInfo with
  | .thmInfo baseThm, .thmInfo candThm =>
    if baseThm.levelParams != candThm.levelParams || !Lean.Expr.equal baseThm.type candThm.type then
      IO.println s!"KERNEL_AUDIT_TYPE_MISMATCH decl={declName}"
      IO.Process.exit 1
  | _, _ =>
    IO.println s!"KERNEL_AUDIT_ERR decl_not_theorem={declName}"
    IO.Process.exit 1
  let (axioms, _) ← Lean.Core.CoreM.toIO (Lean.collectAxioms declName)
    { fileName := "<audit>", fileMap := Lean.FileMap.ofString "" }
    { env := candEnv }
  let allowed : List String := ["propext", "Classical.choice", "Quot.sound"]
  let axNames := axioms.toList.map toString
  let forbidden := axNames.filter (fun a => !allowed.contains a)
  let axList := String.intercalate ", " axNames
  if !forbidden.isEmpty then
    let forbList := String.intercalate ", " forbidden
    IO.println s!"KERNEL_AUDIT_FORBIDDEN_AXIOMS decl={declName} forbidden=[{forbList}] axioms=[{axList}]"
    IO.Process.exit 1
  IO.println s!"KERNEL_AUDIT_OK decl={declName} axioms=[{axList}]"
EOF

set +e
AXIOM_OUT=$(timeout 120 env -u AUDIT_NONCE LEAN_PATH="$AUDIT_LEAN_PATH" "$LEAN_PREFIX/bin/lean" --run "$AUDIT_SCRIPT_DIR/VerifyAudit.lean" 2>&1)
AXIOM_RC=$?
set -e
if [[ $AXIOM_RC -ne 0 ]]; then
  echo "=== AXIOM_CHECK_FAILED (rc=${AXIOM_RC}) ==="
  echo "$AXIOM_OUT"
  exit 1
fi

# 5. Optional trivial-win check hook (`TRIVIAL_CHECK=1`):
#    Tests whether replacing the target proof span with a single trivial library tactic closes the goal.
TRIVIAL_STATUS=""
if [[ "${TRIVIAL_CHECK:-0}" == "1" ]]; then
  ORIG_FILE="/cache/repo/$TARGET_FILE"
  if [[ -f "$ORIG_FILE" ]]; then
    mapfile -t orig_lines < "$ORIG_FILE"
    mapfile -t cand_lines < "$WORKDIR/$TARGET_FILE"
    orig_len=${#orig_lines[@]}
    cand_len=${#cand_lines[@]}

    pref=0
    while (( pref < orig_len && pref < cand_len )) && [[ "${orig_lines[$pref]}" == "${cand_lines[$pref]}" ]]; do
      pref=$((pref + 1))
    done

    suff=0
    while (( suff < orig_len - pref && suff < cand_len - pref )) && \
          [[ "${orig_lines[$((orig_len - 1 - suff))]}" == "${cand_lines[$((cand_len - 1 - suff))]}" ]]; do
      suff=$((suff + 1))
    done

    PROBE_FILE="$AUDIT_SCRIPT_DIR/VerifyTrivialProbe.lean"
    {
      for (( idx=0; idx<pref; idx++ )); do
        printf '%s\n' "${orig_lines[$idx]}"
      done
      if (( pref < orig_len )) && [[ "${orig_lines[$pref]}" == *":="* ]]; then
        sig_prefix="${orig_lines[$pref]%%:=*}"
        printf '%s:= by first | rfl | trivial | simp | omega\n' "$sig_prefix"
      elif (( pref > 0 )) && [[ "${orig_lines[$((pref - 1))]}" =~ by[[:space:]]*$ ]]; then
        printf '  first | rfl | trivial | simp | omega\n'
      else
        printf '  by first | rfl | trivial | simp | omega\n'
      fi
      for (( idx=orig_len-suff; idx<orig_len; idx++ )); do
        printf '%s\n' "${orig_lines[$idx]}"
      done
    } > "$PROBE_FILE"

    if timeout 15 env -u AUDIT_NONCE LEAN_PATH="${LEAN_PREFIX}/lib/lean:${BASE_LEAN_PATH}" "$LEAN_PREFIX/bin/lean" "$PROBE_FILE" >/dev/null 2>&1; then
      TRIVIAL_STATUS="trivial"
    else
      TRIVIAL_STATUS="non_trivial"
    fi
    rm -f "$PROBE_FILE"
  fi
fi

# Emit the nonce-delimited audit block FIRST (including COMPILE_MS) so untrusted BUILD_OUT
# can never spoof COMPILE_MS or push the audit block past the 2 MB host output cap.
echo "=== AXIOMS:${AUDIT_NONCE} ==="
echo "COMPILE_MS=${COMPILE_MS}"
printf '%s\n' "$AXIOM_OUT"
echo "=== END_AXIOMS:${AUDIT_NONCE} ==="
echo "=== BUILD_OK ==="
if (( ${#BUILD_OUT} > 262144 )); then
  printf '%s\n... [BUILD_OUT truncated] ...\n' "${BUILD_OUT:0:262144}"
else
  printf '%s\n' "$BUILD_OUT"
fi
if [[ -n "$CHECKER_OUT" ]]; then
  echo "=== KERNEL_REPLAY_OK ==="
  printf '%s\n' "$CHECKER_OUT"
fi
if [[ -n "$TRIVIAL_STATUS" ]]; then
  echo "=== TRIVIAL_CHECK ==="
  echo "TRIVIAL_CHECK=${TRIVIAL_STATUS}"
fi
