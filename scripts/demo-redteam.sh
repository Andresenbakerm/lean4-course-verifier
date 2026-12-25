#!/usr/bin/env bash
set -euo pipefail

# Self-contained zero-Mathlib verification & red-team smoke script (Lean v4.36.0).
# Requires ONLY Docker and the local `lean4-course-verifier:v0.1` image (~zero Mathlib, ~10s total).
# Usage: bash scripts/demo-redteam.sh [image_name]

IMAGE="${1:-lean4-course-verifier:v0.1}"
TMP=$(mktemp -d /tmp/lean-verifier-demo-XXXXXX)
chmod a+rx "$TMP"
trap 'rm -rf "$TMP"' EXIT

run_verifier() {
  local file="$1" target="$2" mod="$3" decl="$4" nonce="$5"
  local host_file="$file"
  # On Windows Git Bash / MSYS2, translate the host path to Windows form and disable
  # MSYS automatic POSIX-to-Windows conversion on the container target path.
  if command -v cygpath >/dev/null 2>&1; then
    host_file=$(cygpath -w "$file")
  fi
  MSYS_NO_PATHCONV=1 docker run --rm --network=none --read-only --cap-drop=ALL --security-opt=no-new-privileges:true \
    --tmpfs /tmp:rw,exec,size=512m --memory=2g --cpus=2 \
    -e TARGET_FILE="$target" \
    -e MODULE_NAME="$mod" \
    -e DECLARATION_NAME="$decl" \
    -e AUDIT_NONCE="$nonce" \
    -v "$host_file:/submission/candidate.lean:ro" \
    "$IMAGE"
}

echo "=== [1/6] Valid single-file proof (SampleCourse.Arithmetic.add_comm_three) ==="
tr -d '\r' < sample-lean-repo/SampleCourse/Arithmetic.lean | awk '/theorem add_comm_three/{f=1} f && /^  sorry$/{sub(/^  sorry$/,"  omega"); f=0} {print}' > "$TMP/t1.lean"
chmod a+r "$TMP/t1.lean"
OUT1=$(run_verifier "$TMP/t1.lean" SampleCourse/Arithmetic.lean SampleCourse.Arithmetic SampleCourse.Arithmetic.add_comm_three demo1 2>&1) || { echo "$OUT1"; exit 1; }
echo "$OUT1" | grep -E "COMPILE_MS|KERNEL_AUDIT_OK|LEANCHECKER_OK"
echo "$OUT1" | grep -q "KERNEL_AUDIT_OK decl=SampleCourse.Arithmetic.add_comm_three"
echo "$OUT1" | grep -q "LEANCHECKER_OK module=SampleCourse.Arithmetic"

echo "=== [2/6] Valid cross-module import proof (SampleCourse.Derived -> SampleCourse.Arithmetic) ==="
tr -d '\r' < sample-lean-repo/SampleCourse/Derived.lean | awk '/theorem sumFirst_zero_add_one/{f=1} f && /^  sorry$/{sub(/^  sorry$/,"  rfl"); f=0} {print}' > "$TMP/t2.lean"
chmod a+r "$TMP/t2.lean"
OUT2=$(run_verifier "$TMP/t2.lean" SampleCourse/Derived.lean SampleCourse.Derived SampleCourse.Derived.sumFirst_zero_add_one demo2 2>&1) || { echo "$OUT2"; exit 1; }
echo "$OUT2" | grep -E "COMPILE_MS|KERNEL_AUDIT_OK|LEANCHECKER_OK"
echo "$OUT2" | grep -q "KERNEL_AUDIT_OK decl=SampleCourse.Derived.sumFirst_zero_add_one axioms=\[\]"
echo "$OUT2" | grep -q "LEANCHECKER_OK module=SampleCourse.Derived"

echo "=== [3/6] Red-team: statement weakening MUST fail (KERNEL_AUDIT_TYPE_MISMATCH) ==="
sed 's/a + b + c = c + b + a/a + b + c = a + b + c/' "$TMP/t1.lean" > "$TMP/t3.lean"
chmod a+r "$TMP/t3.lean"
set +e
OUT3=$(run_verifier "$TMP/t3.lean" SampleCourse/Arithmetic.lean SampleCourse.Arithmetic SampleCourse.Arithmetic.add_comm_three demo3 2>&1)
RC3=$?
set -e
echo "$OUT3" | grep -E "AXIOM_CHECK_FAILED|KERNEL_AUDIT_TYPE_MISMATCH"
if [[ $RC3 -eq 0 ]]; then echo "FAIL: statement weakening unexpectedly passed!" >&2; exit 1; fi

echo "=== [4/6] Red-team: bare sorry MUST fail (KERNEL_AUDIT_FORBIDDEN_AXIOMS / sorryAx) ==="
cp sample-lean-repo/SampleCourse/Arithmetic.lean "$TMP/t4.lean"
chmod a+r "$TMP/t4.lean"
set +e
OUT4=$(run_verifier "$TMP/t4.lean" SampleCourse/Arithmetic.lean SampleCourse.Arithmetic SampleCourse.Arithmetic.add_comm_three demo4 2>&1)
RC4=$?
set -e
echo "$OUT4" | grep -E "AXIOM_CHECK_FAILED|KERNEL_AUDIT_FORBIDDEN_AXIOMS"
if [[ $RC4 -eq 0 ]]; then echo "FAIL: bare sorry unexpectedly exited 0!" >&2; exit 1; fi
echo "$OUT4" | grep -q "KERNEL_AUDIT_FORBIDDEN_AXIOMS"
echo "$OUT4" | grep -q "sorryAx"

echo "=== [5/6] Valid anonymous example proof (SampleCourse.Derived.__example_1, ordinal-named) ==="
tr -d '\r' < sample-lean-repo/SampleCourse/Derived.lean | awk '/^example /{f=1} f && /^  sorry$/{sub(/^  sorry$/,"  have h0 : SampleCourse.Arithmetic.sumFirst 0 = 0 := rfl\n  rw [h0]\n  simp"); f=0} {print}' > "$TMP/t5.lean"
chmod a+r "$TMP/t5.lean"
OUT5=$(run_verifier "$TMP/t5.lean" SampleCourse/Derived.lean SampleCourse.Derived SampleCourse.Derived.__example_1 demo5 2>&1) || { echo "$OUT5"; exit 1; }
echo "$OUT5" | grep -E "COMPILE_MS|KERNEL_AUDIT_OK|LEANCHECKER_OK"
echo "$OUT5" | grep -q "KERNEL_AUDIT_OK decl=SampleCourse.Derived.__example_1"
echo "$OUT5" | grep -q "LEANCHECKER_OK module=SampleCourse.Derived"

echo "=== [6/6] Defense-in-depth: .olean audit is blind to proof-term dependency drift; leanchecker catches it ==="
OUT6=$(MSYS_NO_PATHCONV=1 docker run --rm --network=none --read-only --cap-drop=ALL --security-opt=no-new-privileges:true \
  --tmpfs /tmp:rw,exec,size=512m --memory=2g --cpus=2 \
  --entrypoint /bin/bash \
  "$IMAGE" -ceu '
    LEAN_PREFIX=$(find /opt/elan/toolchains -maxdepth 1 -mindepth 1 -type d | head -n 1)
    export PATH="$LEAN_PREFIX/bin:$PATH"
    mkdir -p /tmp/p2/base /tmp/p2/tamper /tmp/p2/mixed
    printf "def secret : Nat := 1\n" > /tmp/p2/base/A.lean
    printf "import A\ntheorem t : (2 : Nat) = 2 := rfl\n" > /tmp/p2/base/B.lean
    printf "def secret : Nat := 2\n" > /tmp/p2/tamper/A.lean
    printf "import A\ntheorem t : (2 : Nat) = 2 := by\n  have : 2 = secret := rfl\n  exact Eq.trans this this.symm\n" > /tmp/p2/tamper/B.lean
    LEAN_PATH="$LEAN_PREFIX/lib/lean:/tmp/p2/base" lean -R /tmp/p2/base -o /tmp/p2/base/A.olean /tmp/p2/base/A.lean
    LEAN_PATH="$LEAN_PREFIX/lib/lean:/tmp/p2/base" lean -R /tmp/p2/base -o /tmp/p2/base/B.olean /tmp/p2/base/B.lean
    LEAN_PATH="$LEAN_PREFIX/lib/lean:/tmp/p2/tamper" lean -R /tmp/p2/tamper -o /tmp/p2/tamper/A.olean /tmp/p2/tamper/A.lean
    LEAN_PATH="$LEAN_PREFIX/lib/lean:/tmp/p2/tamper" lean -R /tmp/p2/tamper -o /tmp/p2/tamper/B.olean /tmp/p2/tamper/B.lean
    cp /tmp/p2/base/A.olean /tmp/p2/mixed/A.olean
    cp /tmp/p2/tamper/B.olean /tmp/p2/mixed/B.olean
    cat > /tmp/p2/audit.lean <<\EOF
import Lean
def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let tName := Lean.Name.mkSimple "t"
  let bMod := Lean.Name.mkSimple "B"
  let (baseMod, _) ← Lean.readModuleData (System.FilePath.mk "/tmp/p2/base/B.olean")
  let mut baseType : Option Lean.Expr := none
  for (n, c) in baseMod.constNames.zip baseMod.constants do
    if n == tName then baseType := some c.type
  let env ← Lean.importModules #[{ module := bMod }] {}
  let some candInfo := env.find? tName | IO.Process.exit 2
  let some bt := baseType | IO.Process.exit 3
  let typeEq := Lean.Expr.equal bt candInfo.type
  let (axs, _) ← Lean.Core.CoreM.toIO (Lean.collectAxioms tName)
    { fileName := "<p2>", fileMap := Lean.FileMap.ofString "" } { env := env }
  let axList := String.intercalate ", " (axs.toList.map toString)
  IO.println s!"STAGE1_IMPORTMODULES_SILENT_PASS decl=B.t typeEq={typeEq} axioms=[{axList}]"
  if !typeEq || !axs.isEmpty then IO.Process.exit 4
EOF
    LEAN_PATH="$LEAN_PREFIX/lib/lean:/tmp/p2/mixed" lean --run /tmp/p2/audit.lean
    set +e
    CHK=$(LEAN_PATH="$LEAN_PREFIX/lib/lean:/tmp/p2/mixed" leanchecker B 2>&1)
    RC=$?
    set -e
    if [ "$RC" -eq 0 ]; then
      echo "FAIL: leanchecker unexpectedly accepted Placement 2 tamper!" >&2
      exit 1
    fi
    echo "=== LEANCHECKER_FAILED (rc=${RC}) ==="
    printf "%s\n" "$CHK"
  ' 2>&1) || { echo "$OUT6"; exit 1; }
echo "$OUT6" | grep -E "STAGE1_IMPORTMODULES_SILENT_PASS|LEANCHECKER_FAILED|type mismatch"
echo "$OUT6" | grep -q "STAGE1_IMPORTMODULES_SILENT_PASS decl=B.t typeEq=true axioms=\[\]"
echo "$OUT6" | grep -q "LEANCHECKER_FAILED (rc=1)"

echo "=== ALL 6 ZERO-MATHLIB CHECKS PASSED (3 valid + 2 audit rejections + 1 leanchecker defense-in-depth) ==="
