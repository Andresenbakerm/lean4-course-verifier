# Security & Soundness Policy — lean4-course-verifier

`lean4-course-verifier` is verification infrastructure. Mathematical soundness, verifier isolation, and honest reporting of measured limits matter more than feature velocity.

## Reporting a Vulnerability or Soundness Bypass

Please report verifier escapes, axiom-smuggling bypasses, statement-weakening ("eraser") exploits, or container escapes privately via **GitHub Private Vulnerability Reporting** (**Security** tab → **Report a vulnerability**). For non-security bugs or feature questions, use repository **Issues**.

Please include a minimal reproduction (for Lean soundness bypasses, the exact `.lean` submission and target declaration).

## Soundness & Verification Threat Model

`lean4-course-verifier` assumes **all submitted Lean 4 proofs are adversarial** (whether written by a student, an AI agent, or a malicious client). We strictly separate controls **Implemented Today** from controls on the **Roadmap**.

### Synchronous Verification Pipeline (Implemented Today)

1. **Layer 1 — Fast Rust Pre-Screen & Strict Span Lock (`crates/pah-core` — Soundness vs. DoS Split):**
   - Lexer-aware **Strict Span Lock**: locks all bytes before the top-level `:=` of the target declaration and all lines after the target declaration (preventing definition drift in imports, `def`s, `instance`s, and theorem signatures).
   - **Load-bearing soundness controls (when `leanchecker`/`lake comparator` is not run synchronously):** Rejects column-0 top-level declarations/commands inside proof bodies and build-time code-execution / kernel-bypass mechanisms (`sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `run_tac`, `elab_rules`, `macro_rules`, `builtin_initialize`, `run_cmd`, `#eval`, `#exit`, and `set_option` — including `set_option debug.skipKernelTC true`, confirmed settable in Lean `v4.36.0`, intentionally trading away `set_option maxHeartbeats` rather than maintaining a fragile allowlist). On multi-file targets without synchronous kernel replay, this blocklist is the sole barrier preventing a submission from mutating sibling `.olean`s at elaboration time (see Structural Limit below).
   - **Compile-time / DoS guard only:** Blocks `decide` strictly to prevent slow kernel reduction / `Classical.dec` timeouts (`decide` is kernel-checked, not a soundness flaw).
2. **Layer 2 — Zero-Network, Read-Only, Unprivileged (`UID 10001`) Docker Execution:**
   - Every candidate compiles offline inside `--network=none --read-only --cap-drop=ALL --security-opt=no-new-privileges:true --user=10001:10001` with strict CPU, RAM, PID, tmpfs (`nosuid,nodev`), and hard compile/audit timeouts.
3. **Layer 3 — Synchronous `leanchecker` Kernel Replay (`v4.28.0+`, no `--fresh`, Positive-Evidence Invariant):**
   - `docker/lean-verifier/verify.sh` runs core Lean's built-in `leanchecker <Module>` synchronously against the untouched read-only baseline `.olean` tree (replaying every declaration in the candidate module and catching multi-file proof-term dependency tampering — see Placement 2 below).
   - **Positive-evidence invariant:** Every verification step must emit explicit positive evidence that it ran (not just absence of error) and fail closed if the checker binary is missing (`LEANCHECKER_MISSING`, `rc=1`). On success, `verify.sh` emits `LEANCHECKER_OK module=<mod> ms=<ms>` (asserted in CI by `scripts/demo-redteam.sh`); a silent step cannot be distinguished from a step that never executed.
4. **Layer 4 — Standalone `.olean` Type & Axiom Audit (`VerifyAudit.lean`, No Untrusted Macro Elaboration):**
   - A standalone Lean auditor inspects the single copied candidate `.olean` outside `$WORKDIR` with sysroot-first `LEAN_PATH` via `Lean.readModuleData` and `Lean.importModules` (never elaborating untrusted user syntax or `#print axioms` macros), fails closed if the unmodified baseline `.olean` is missing, verifies `.thmInfo` kind, exact `levelParams`, `Lean.Expr.equal`, and exported `constNames` diff against the baseline, and collects transitive axioms via `Lean.Core.CoreM.toIO (Lean.collectAxioms ...)`.
   - Only `propext`, `Classical.choice`, and `Quot.sound` are permitted by the default global whitelist. Parsing is strictly **fail-closed** across a per-run nonce-delimited block.

### Documented Structural Limit — Multi-File Proof-Term Dependency Tampering (Placement 2)

We empirically confirmed on Lean `v4.36.0` that **`Lean.importModules` is a loader, not a checker**, and does **not** validate sibling `.olean` hashes when loading a candidate module:

- **Worked Example (Placement 2):** Baseline `A.lean` defines `def secret : Nat := 1`. Suppose a malicious build compiles `B.lean` (`import A; theorem t : (2 : Nat) = 2 := Eq.trans (show 2 = secret from rfl) (show secret = 2 from rfl)`) against a tampered `A.olean` (`secret := 2`), and the audit then mixes the unmodified baseline `A.olean` (`secret := 1`) with candidate `B.olean`.
- **Stage-1-only result (`Lean.importModules` + `ConstantInfo.type` + `Lean.collectAxioms`):** **Passes silently** (`type = (2 = 2)`, `axioms = []`), because `secret` appears only in `B`'s proof term and not in its type.
- **Kernel replay result (`leanchecker B`, no `--fresh`):** **Catches it immediately (`rc=1`):** `(kernel) let-declaration type mismatch 'this'` (`0.69 s` on the 2-file fixture; **`6.91 s`** at full Mathlib scale on `Analysis.Section_2_2` against a tampered `Section_2_1.olean`, while known-good Mathlib controls pass in `19.56–19.69 s`).
- **Scope Rule & Trust Chain:** Stage-1-only (`Lean.importModules` without `leanchecker`/`lake comparator`) **cannot** be treated as adversarial on multi-file repositories. Single-file targets have no sibling `.olean` to tamper with; any multi-file target **requires** single-module `leanchecker` (`v4.28.0+`, measured at `16–20 s` warm on Mathlib) or `lake comparator` before any final grade. When running `leanchecker` without `--fresh`, baseline integrity comes from the **read-only immutable baseline mount** rather than full transitive Mathlib replay — for production course deployments, pack the pre-verified baseline `.olean` tree into a **SHA-256-checksummable read-only `squashfs` image** so operators and instructors can verify baseline provenance directly.

### Planned Hardening (Not Yet Wired Everywhere)

- **Move `example` → `theorem __example_<k>` rewrite into `pah-core`:** Currently `harvester.rs`'s lexer-aware ordinal assignment is covered by `cargo test`, while the verification-time rewrite lives in `docker/lean-verifier/verify.sh`'s `awk` helper. Unifying both in `pah-core` is a prerequisite before grading live student files.
- **Extract `VerifyAudit.lean` out of inline bash heredocs:** Currently the security-critical Lean audit program is emitted inline from heredocs inside `docker/lean-verifier/verify.sh` and `docker/tao-verifier/verify-tao.sh`. Moving it into a standalone tracked `.lean` source file in the repository makes it directly readable, diffable, and reviewable alongside precompilation.
- **Precompile `VerifyAudit` & wire synchronous `leanchecker` into `docker/tao-verifier/verify-tao.sh`:** Precompiling `VerifyAudit` removes the `~40 s` / `4.0 GiB` interpreted `import Lean` overhead on Mathlib targets.
- **Optional full transitive replay:** Core Lean `v4.36.0+` ships `lake comparator` and `leanchecker --fresh` for environments requiring independent multi-kernel / full transitive re-checking.

## Self-Hosted Deployment Requirements

- **Isolate container dispatch in production:** Do not mount `/var/run/docker.sock` directly into a public-facing web process (root-equivalent on the host). Dispatch verification jobs to an isolated rootless Docker/Podman or gVisor (`runsc`) worker, or enforce a strict allowlisting socket proxy.
- **Storage, RAM & Concurrency Requirements (Hard Prerequisites for Mathlib):**
  - Place external Mathlib `.olean` caches on a **local SSD/NVMe filesystem or a SHA-256-checksummable read-only `squashfs` loopback image** — **never** on NFS, SMB, or a FUSE/user-share overlay (Unraid's `/mnt/user` `fuse.shfs` amplified `Analysis.Section_2_2` into `170–179 s` wall-clock I/O wait, whereas direct local SSD measured `41.95 s` cold vs. `37.71 s` warm — a 10% delta, making startup cache-warming optional rather than a hard precondition).
  - **Per-toolchain disk sizing:** Building course baselines requires the course's exact Lean toolchain and Mathlib pin (for example, Freiburg's `leancourse_exercises` pins `v4.34.0` while `teorth/analysis` pins `v4.36.0`). Each distinct Mathlib pin requires its own prebuilt `.olean` cache (~10 GiB on local SSD) — e.g., three courses on three separate toolchains need ~30 GiB of local SSD before a single student submission arrives.
  - **Measured RAM & CPU sizing:** Direct `lean -o` + `leanchecker` (no `--fresh`) peaked at **`2.15–2.57 GiB` (`memory.peak`) and ~203% CPU (~2 logical threads) per concurrent worker** on `Analysis.Section_2_2` (`4.0 GiB` when also running interpreted `lean --run VerifyAudit.lean`). Provision **~2.5 GiB RAM per concurrent worker** (`~4 GiB` with interpreted audit) and cap concurrency at roughly **half your logical CPU cores**.
  - **Retryable infrastructure timeouts:** Treat environmental timeouts (`rc=124`) as a **retryable infrastructure state** rather than surfacing them as proof rejections.
- **Never run `LocalLake` or `PrecheckOnly` for untrusted submissions** (`LocalLake` compiles untrusted Lean code on the host; `PrecheckOnly` performs no kernel check).
