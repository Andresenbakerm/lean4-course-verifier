# lean4-course-verifier

[![CI](https://github.com/Andresenbakerm/lean4-course-verifier/actions/workflows/ci.yml/badge.svg)](https://github.com/Andresenbakerm/lean4-course-verifier/actions/workflows/ci.yml)

**Self-hosted, offline Lean 4 homework checking — harvests exercises from your course repo and verifies each submission proves the assigned statement (Apache-2.0).**

*Personal open-source project by Matthew Baker — not affiliated with my employer.*

---

## Why This Exists (Instructor & Maintainer Overview)

Lean is a language for writing mathematical proofs so a computer can check them. When someone formalizing a course problem set leaves an exercise for students to complete, they write `sorry` — a placeholder meaning *"fill this proof in."*

The basic grading loop is simple: take a stencil with `sorry`, compile the student's submission, and check for a green checkmark. The subtle part is that a green checkmark alone does not prove the student answered the assigned question honestly:

1. **Changing the question:** Editing `a + b + c = c + b + a` to `a + b + c = a + b + c` (or redefining a helper symbol it refers to) compiles cleanly with an identical green checkmark.
2. **Assuming what you were supposed to prove:** Declaring a custom `axiom` lets anything follow without proof.
3. **Hiding the hole or turning off the referee:** Burying `sorry` inside a helper/macro, or setting `set_option debug.skipKernelTC true` (verified settable in Lean `v4.36.0`), silences or bypasses kernel checking.

This repository splits verification across **two layers — both are required for the full adversarial claim**:
- **Host Pre-Check Layer (`crates/pah-core`, Rust):** Enforces the **Strict Span Lock** (freezing every byte before the target declaration's top-level `:=` and everything after it) and the **pre-screen blocklist** (`run_cmd`, `#eval`, `macro_rules`, `elab_rules`, `run_tac`, `set_option`, `native_decide`), plus the intro-course harvester (named `theorem`/`lemma` declarations and anonymous `example` exercises via line-shift-safe file-ordinal naming `__example_1`, `__example_2`, ...).
- **Offline Docker Kernel Container (`docker/lean-verifier/verify.sh`):** Runs offline compilation inside a zero-network, read-only, unprivileged (`UID 10001`) container, followed by **synchronous `leanchecker` replay** (`v4.28.0+`, no `--fresh`, catching multi-file proof-term dependency tampering) and a **standalone `.olean` type & axiom-whitelist audit** (`VerifyAudit.lean`, comparing `.thmInfo`, `levelParams`, `Lean.Expr.equal`, exported `constNames` diff, and enforcing `propext`/`Classical.choice`/`Quot.sound` with `rc=1` on forbidden axioms like `sorryAx`). Calling the container directly (as in the Docker-only Quick Start below) runs offline compilation, `leanchecker`, and the `.olean` type/axiom audit — it does **not** run `pah-core`'s Rust span lock or textual pre-screen.

*(Audience note: this README documents the threat model for instructors and maintainers. Any student-facing portal built on top should describe only what the checker verifies — never present the cheat catalogue to students.)*

---

## Quick Start (Docker + Bash Only — Zero Mathlib, Zero Rust Required)

The included `sample-lean-repo/` (`leanprover/lean4:v4.36.0`) has **zero Mathlib dependencies**, and the demo verifier runs entirely inside Docker — no 10 GB Mathlib cache and no Rust toolchain needed on your machine:

```bash
# 1. Build the zero-Mathlib Lean 4.36.0 verifier image (~3–4 min cold build on a laptop)
docker build -t lean4-course-verifier:v0.1 -f docker/lean-verifier/Dockerfile .

# 2. Run the 6-check verification, red-team & defense-in-depth smoke suite (~1s compile per check)
bash scripts/demo-redteam.sh lean4-course-verifier:v0.1
```

*(Tested end-to-end on **Linux** (Docker Engine + bash, including GitHub Actions `ubuntu-latest`) and a **clean Windows 11 laptop** (Docker Desktop + Git Bash, zero Rust installed; `241s` cold build, `6/6` pass). macOS has not been verified end-to-end yet. Optional developer tests for the Rust harvester, lexer, span-lock & parser require a Rust toolchain: `cargo test --workspace`, 23 tests.)*

Expected output (measured on an idle 6-core Ryzen 5 5500 over local SSD):

```text
=== [1/6] Valid single-file proof (SampleCourse.Arithmetic.add_comm_three) ===
COMPILE_MS=1065
KERNEL_AUDIT_OK decl=SampleCourse.Arithmetic.add_comm_three axioms=[propext, Quot.sound]
LEANCHECKER_OK module=SampleCourse.Arithmetic ms=832
=== [2/6] Valid cross-module import proof (SampleCourse.Derived -> SampleCourse.Arithmetic) ===
COMPILE_MS=1229
KERNEL_AUDIT_OK decl=SampleCourse.Derived.sumFirst_zero_add_one axioms=[]
LEANCHECKER_OK module=SampleCourse.Derived ms=836
=== [3/6] Red-team: statement weakening MUST fail (KERNEL_AUDIT_TYPE_MISMATCH) ===
=== AXIOM_CHECK_FAILED (rc=1) ===
KERNEL_AUDIT_TYPE_MISMATCH decl=SampleCourse.Arithmetic.add_comm_three
=== [4/6] Red-team: bare sorry MUST fail (KERNEL_AUDIT_FORBIDDEN_AXIOMS / sorryAx) ===
=== AXIOM_CHECK_FAILED (rc=1) ===
KERNEL_AUDIT_FORBIDDEN_AXIOMS decl=SampleCourse.Arithmetic.add_comm_three forbidden=[sorryAx] axioms=[sorryAx]
=== [5/6] Valid anonymous example proof (SampleCourse.Derived.__example_1, ordinal-named) ===
COMPILE_MS=671
KERNEL_AUDIT_OK decl=SampleCourse.Derived.__example_1 axioms=[propext]
LEANCHECKER_OK module=SampleCourse.Derived ms=806
=== [6/6] Defense-in-depth: .olean audit is blind to proof-term dependency drift; leanchecker catches it ===
STAGE1_IMPORTMODULES_SILENT_PASS decl=B.t typeEq=true axioms=[]
=== LEANCHECKER_FAILED (rc=1) ===
(kernel) let-declaration type mismatch 'this'
=== ALL 6 ZERO-MATHLIB CHECKS PASSED (3 valid + 2 audit rejections + 1 leanchecker defense-in-depth) ===
```

Check `[2/6]` exercises a **cross-module import** (`SampleCourse.Derived` importing `SampleCourse.Arithmetic`), and check `[5/6]` exercises an **anonymous `example`** using line-shift-safe ordinal naming (`__example_1`). Check `[6/6]` constructs a two-module fixture (`B` compiled against a modified sibling `A`, then audited against the untouched baseline `A`) to demonstrate a structural limit rather than a direct student attack: `Lean.importModules` + `ConstantInfo.type` + `Lean.collectAxioms` passes silently (`typeEq=true`, `axioms=[]`), whereas `leanchecker` replay rejects it immediately — which is why the container both symlinks siblings from the read-only baseline and runs synchronous `leanchecker` replay as defense-in-depth.

---

## Relationship to `robertylewis/lean4-autograder` & `lake comparator`

- **[`robertylewis/lean4-autograder`](https://github.com/robertylewis/lean4-autograder-main)** already delegates soundness to Comparator inside a `landrun` sandbox and supports custom allowed axioms. If your department uses Gradescope, use `lean4-autograder` — this project does **not** claim a soundness advantage over it.
- This prototype explores the narrower **self-hosted deployment & course-policy workflow** outside paid Gradescope (e.g., European or non-Gradescope departments), shared read-only Mathlib `.olean` mounts (`docker/tao-verifier/`), configurable per-assignment tactic restrictions, and TA triage of oversized LLM proofs.

---

## Threat Model, Measured Limits & Real-Material Benchmarks

- **[SECURITY.md](SECURITY.md)** — Full threat model, single-file vs. multi-file soundness scope (including the demonstrated Placement 2 `Lean.importModules` bypass caught by `leanchecker`), read-only/`squashfs` baseline trust chain, and local-SSD deployment requirements.
- **[REAL_MATERIAL_REPORT.md](REAL_MATERIAL_REPORT.md)** — Empirical evaluation against three real public courses (`pfaffelh/leancourse_exercises` Winter 2026/27, *Mathematics in Lean*, and Terence Tao's *Analysis I* Chapter 2), including harvest coverage (`2.7%` → `82.4%` on Freiburg after adding ordinal `example` support), `4/76` MIL equation-compiler false rejections, cross-exercise `sorryAx` (`lean4-autograder` issue #17), and Cold vs. Warm + `Concurrency = 2` Mathlib SSD timings.

---

## License

[Apache-2.0](LICENSE)
