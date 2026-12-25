# Real-Material Evaluation Report — Lean 4 Course Verifier (2026-12-25)

> [!IMPORTANT]
> **Two Co-Headline Findings from Testing Against Real Course Repositories:**
> 1. **Harvest Coverage on Intro Courses (`2.7%` → `82.4%` after fixing anonymous `example`s):** Before testing on real coursework, our harvester saw only **13 of 488 `sorry`s (2.7%)** in Freiburg's live Winter 2026/27 course (`pfaffelh/leancourse_exercises`) because **83.4% (407/488)** sit in anonymous `example` declarations (and **56.0%** in *Mathematics in Lean*). Adding anonymous `example` harvesting with **line-shift-immune ordinal naming (`__example_1`, `__example_2`, ...)** — invariant when an earlier proof expands across multiple lines — jumped coverage to **402 / 488 (82.4%)** on Freiburg and **225 / 334 (67.4%)** on MIL (the remainder being `def`/`instance` exercises and multi-`sorry` `calc` blocks).
> 2. **Multi-File `LEAN_PATH` Shadowing (`100%` FRR → `0%` after fix):** The first real multi-file repository the verifier ever saw (`teorth/analysis`, `Analysis/Section_2_2.lean`) produced a **100% false-rejection rate**, while **35 unit tests** *(full-workspace count at the time of that run; this standalone verifier export contains the **23 `pah-core` tests**, excluding unexported coordinator/CLI crates)* **and three red-team cases stayed green the entire time**. Every Lean course repository above toy scale is multi-file.

---

## 1. Methodology & Prior Measurement Correction

- **Why we re-ran cleanly:** An earlier interactive shell run used bash's `time` builtin over SSH, whose stderr output shifted by one step relative to block-buffered `echo` lines on stdout — initially making `leanchecker` appear to cost `209s` (confirming prior expectations about slow replay) when `209s` was actually a cold compile.
- **Authoritative Hardware & Runs (`task-1069` & `task-1106`):** Measured on an idle **AMD Ryzen 5 5500 (6 physical cores / 12 logical threads, 15.5 GiB RAM)** running Unraid, with the Mathlib cache mounted directly from local btrfs SSD (`/mnt/cache`, zero `fuse.shfs`). Every step timed via `date +%s%3N` written to per-step files (`/tmp/times/summary.txt`), preceded by `sync; echo 3 > /proc/sys/vm/drop_caches` for Cold vs. Warm comparison, capturing Linux `cgroupv2 memory.peak`. Because a 6-core Ryzen 5 5500 is modest hardware, these are **measured floor numbers** — a typical department server will be faster.

---

## 2. Zero-Mathlib Sandbox & Cross-Module Regression (`scripts/demo-redteam.sh`, Lean `v4.36.0`)

Zero Mathlib required (~1s compile per check):
1. Valid single-file proof (`SampleCourse.Arithmetic.add_comm_three`): **`852 ms`** — `KERNEL_AUDIT_OK ... axioms=[propext, Quot.sound]`.
2. Valid cross-module import (`SampleCourse.Derived` → `SampleCourse.Arithmetic`): **`857 ms`** — `KERNEL_AUDIT_OK ... axioms=[]`.
3. Red-team statement weakening (`a + b + c = a + b + c`): **REJECTED (`rc=1`)** — `KERNEL_AUDIT_TYPE_MISMATCH`.
4. Red-team bare `sorry`: **REJECTED (`rc=1`)** — `KERNEL_AUDIT_FORBIDDEN_AXIOMS ... forbidden=[sorryAx]` (standalone container CI guard).
5. Valid anonymous `example` (`SampleCourse.Derived.__example_1`): verified end-to-end via ordinal `example` → `theorem __example_1` rewrite + `leanchecker` (`LEANCHECKER_OK`) + `VerifyAudit.lean` (invariant under multi-line proof-body line shifts).
6. Defense-in-depth Placement 2 fixture (`B.t` compiled against a modified sibling `A`, audited against untouched baseline `A`): demonstrates that `Lean.importModules` + `ConstantInfo.type` + `Lean.collectAxioms` passes silently (`STAGE1_IMPORTMODULES_SILENT_PASS decl=B.t typeEq=true axioms=[]`), while synchronous `leanchecker` replay catches it immediately (`LEANCHECKER_FAILED (rc=1)` — `(kernel) let-declaration type mismatch 'this'`).

---

## 3. Real Course Harvest Coverage & Official-Solution FRR

| Real Course Repository | Toolchain | Code-Level `sorry`s | Breakdown by Declaration Kind | Harvested *(Before → After `example` fix)* | Coverage *(Before → After)* |
| :--- | :-: | :-: | :--- | :-: | :-: |
| **`pfaffelh/leancourse_exercises`** *(Freiburg Winter 2026/27 — live)* | `v4.34.0` | **488** | `407` `example` (83.4%), `53` `def`, `15` `instance`, `13` `theorem`/`lemma` | `13` → **`402`** | `2.7%` → **`82.4%`** |
| **`leanprover-community/mathematics_in_lean`** *(MIL)* | `v4.34.0` | **334** | `187` `example` (56.0%), `113` `theorem`/`lemma`, `21` `def`, `13` `instance` | `80` → **`225`** | `24.0%` → **`67.4%`** |
| **`teorth/analysis` Ch. 2** *(`Section_2_1`–`2_3`, Mathlib)* | `v4.36.0` | **31** | `24` `theorem`/`lemma` (77.4%), `4` `def`, `3` `instance`, `0` `example` | **`24`** *(28 incl. epilogue)* | **`77.4%`** |

*(Toolchain compatibility confirmed: built-in `leanchecker` merged into core Lean 4 in **`v4.28.0`**, so both Freiburg and MIL at **`v4.34.0`** already ship `leanchecker` in-toolchain with no Mathlib bump required.)*

### Stage-1 Precheck & Strict Span Lock on Official Author Solutions (*Mathematics in Lean*, `N = 76` paired named theorems)
Spliced **76** official author-written solutions from `MIL/*/solutions/Solutions_*.lean` directly into their stencil slots:
- **Passed Stage-1 precheck:** **72 / 76 (94.7%)**
- **False Rejections:** **4 / 76 (5.3% FRR)** — **100% (4/4)** in `C06_Discrete_Mathematics/S03_Inductive_Structures.lean`, all from **equation-compiler pattern-matching proofs** (`| var m, n, C, h => ...`) with no `:=`, which violate Strict Span Lock when stencils end in `:= sorry`.
- **Empirical refutation of the trivial-win rule:** **2 / 72 (2.8%)** of the textbook authors' *own official solutions* scored `0 pts` under our single-tactic trivial-win rule — settling empirically that the rule penalizes correct idiomatic answers and should be dropped for coursework.
- **Additional defects surfaced:** `1/76` `_root_.` namespace bug (`C05S03._root_.Nat.Prime.eq_of_dvd_of_prime` — **FIXED** in `harvester.rs`); cross-declaration dependency (`theorem size_flip` requires `def flip := sorry` immediately above it).

---

## 4. Category A — Bugs & Environment Defects Found and Fixed

1. **Multi-File `LEAN_PATH` Package-Root Shadowing (100% FRR → 0%, FIXED):** Staging only `/tmp/audit-cand-lib/Analysis/Section_2_2.olean` first on `LEAN_PATH` shadowed the entire `Analysis` package root, hiding `Analysis.Section_2_1.olean`. Fixed in `verify-tao.sh` & `verify.sh` via `cp -rs "$BASE_LIB_DIR/."` after candidate exit + permanent `SampleCourse/Derived.lean` CI regression.
2. **Anonymous `example` Harvest Blindspot (`2.7%` → `82.4%` on Freiburg, FIXED):** Added `example` harvesting using **1-based file-ordinal synthetic names (`__example_1`, `__example_2`, ...)** rather than line numbers (so multi-line proof bodies never shift synthetic names below them), plus `_root_.` namespace fix in `harvester.rs` and ordinal `example` → `theorem __example_<k>` rewrite in `verify.sh`. *(Known hardening TODOs before live course grading: (1) `cargo test` covers `harvester.rs`'s lexer-aware ordinal assignment, whereas the verification-time rewrite currently lives in `verify.sh`'s `awk` helper — moving the rewrite into `pah-core` so ordinal assignment and rewriting share one lexer and one unit-test suite is required before grading real instructor files; (2) `VerifyAudit.lean` is currently emitted inline from a bash heredoc inside `verify.sh` / `verify-tao.sh` — extracting that security-critical Lean code into a standalone tracked source file makes it directly auditable by external reviewers.)*
3. **`fuse.shfs` I/O Amplification & Corrected Deployment Requirement:**
   - Over Unraid `/mnt/user` (`fuse.shfs`), `Analysis/Section_2_2.lean` took `~170–179s` wall-clock (`shfs` at `118.6%` CPU, load average `10–11.8`).
   - On direct local btrfs SSD (`/mnt/cache`), Cold (`41.95 s` after `drop_caches`) vs. Warm (`37.71 s`) differed by only **~10%**. The dominant variable was always the filesystem, not a cold page cache.
   - **Data-backed deployment requirement:** **Local SSD/NVMe (no network filesystem or FUSE/user-share overlay) + `~2.5 GiB` RAM per concurrent `compile + leanchecker` worker** (or `4 GiB` if running interpreted `VerifyAudit.lean`). Startup cache-warming is a minor nicety (~10%), not a hard precondition.
4. **`lake env` Overhead (`8.8 s` on SSD / `28.1 s` on FUSE)** & **Windows CRLF / UTF-8 BOM Hazard (FIXED via `.gitattributes` `eol=lf` + BOM strip)**.
5. **Standalone Container Axiom Enforcement & Silent-Skip `leanchecker` Replay (FIXED + CI-Guarded):**
   - Previously `VerifyAudit.lean` only reported `KERNEL_AUDIT_OK ... axioms=[sorryAx]` with `rc=0`, relying on `pah-core` to reject forbidden axioms — so invoking the Docker container directly accepted a bare `sorry` with `rc=0`. Wired the global axiom whitelist (`propext`, `Classical.choice`, `Quot.sound`) directly into `VerifyAudit.lean` (`verify.sh` & `verify-tao.sh`) so standalone invocations exit `1` (`KERNEL_AUDIT_FORBIDDEN_AXIOMS`), guarded in CI by `scripts/demo-redteam.sh` check `[4/5]`.
   - Likewise, `verify.sh` previously only printed `=== KERNEL_REPLAY_OK ===` when `leanchecker`'s stdout was non-empty — and skipped silently if neither `leanchecker` nor `lean4checker` was present — making silent success indistinguishable from replay never having run. Updated `verify.sh` to fail closed (`LEANCHECKER_MISSING`, `rc=1`) if absent and always emit positive evidence (`LEANCHECKER_OK module=<mod> ms=<ms>`), asserted by `demo-redteam.sh` on every passing check.
   - *Recurring pattern across four findings today:* multi-file `LEAN_PATH` shadowing (invisible to single-file unit tests), verification-time `example` rewriting in bash `awk` (invisible to `cargo test`), standalone container `sorryAx` acceptance (invisible when tests only ran through `pah-core`), and a `leanchecker` replay step whose silent pass was indistinguishable from never running all shared one root cause — **the system had no positive way to tell you a guarantee wasn't being enforced**.

### Authoritative File-Timed Mathlib Numbers (`Analysis/Section_2_2.lean`, 425 lines + 6,371 Mathlib `.olean`s, Direct `/mnt/cache` SSD, Ryzen 5 5500 6C/12T)

| Step (`task-1069` & `task-1106`, file-timed) | Mode / Cache State | Exit | Wall Time | Result |
| :--- | :--- | :-: | :-: | :--- |
| `step0_lake_env_cold` | Cold (`drop_caches`) | `0` | **`8.82 s`** | Eliminable via cached `/cache/env.sh` |
| `step1_placement2_toy` | `leanchecker B` (**no `--fresh`**, 2-file fixture) | **`1`** | **`0.69 s`** | `(kernel) let-declaration type mismatch 'this'` |
| **`task-1106` Placement 2 at Mathlib scale** | `leanchecker Analysis.Section_2_2` (**no `--fresh`**, tampered `Section_2_1`) | **`1`** | **`6.91 s`** | `(kernel) let-declaration type mismatch 'h_tamper'` *(Stage-1 `importModules` + `typeEq=true` passed silently in `9.57 s`)* |
| `step2_compile_p1_COLD` | Direct `lean -o` (`Nat.succ_eq_add_one`, cold) | `0` | **`41.95 s`** | Clean cold compile |
| `step3_leanchecker_no_fresh_p1_PASS` | `leanchecker Analysis.Section_2_2` (**no `--fresh`**, neg. control) | **`0`** | **`19.56 s`** | Known-good proof passed |
| `step4_collect_axioms_p1` | `lean --run check_ax.lean` (interpreted) | `0` | **`44.09 s`** | `AXIOMS=[]` *(hits `4.0 GiB` cgroup cap)* |
| `step5_compile_p2_WARM` | Direct `lean -o` (`Nat.ge_refl`, warm) | `0` | **`37.71 s`** | Clean warm compile |
| `step6_leanchecker_no_fresh_p2_WARM` | `leanchecker Analysis.Section_2_2` (**no `--fresh`**, neg. control) | **`0`** | **`19.69 s`** | Known-good proof passed |
| `step7_collect_axioms_p2_WARM` | `lean --run check_ax.lean` (interpreted) | `0` | **`39.99 s`** | `AXIOMS=[propext]` |

### Honest Full-Pipeline Throughput & Concurrency Floor (`AMD Ryzen 5 5500`, 6C / 12T)
- **Live `Concurrency = 2` (`compile + leanchecker`, NO interpreted `check_ax.lean`):**
  - `tt-c1`: `compile = 27.10 s` + `leanchecker = 16.18 s` (`53.13 s` total incl. `lake env`), `203.2% CPU`, **`peak = 2.57 GiB`**.
  - `tt-c2`: `compile = 27.17 s` + `leanchecker = 15.98 s` (`53.12 s` total incl. `lake env`), `202.5% CPU`, **`peak = 2.15 GiB`**.
  - **Why `27.1 s` per worker beat `step5`'s `37.7 s`:** `step5` ran inside the same 4 GiB cgroup immediately after `step4` (`lean --run check_ax.lean`) hit the `4.0 GiB` ceiling (triggering cgroup page-cache reclaim), whereas `tt-c1` and `tt-c2` ran in fresh cgroups peaking at `2.15–2.57 GiB` against an already hot host SSD page cache.
- **Full Pipeline Including Interpreted `check_ax.lean` (`40–44 s`):**
  - **Measured today (unoptimized):** `~27–38 s` compile + `~16–20 s` `leanchecker` + `~40–44 s` interpreted `check_ax.lean` = **`~83–102 s` per submission** (~`50–60 s` effective per submission at `concurrency=2`, or **~6–7 hours** for 450 submissions).
  - **Highest-leverage optimization (not yet implemented):** Precompiling `VerifyAudit` to a native binary inside the verifier image removes the `40–44 s` `import Lean` interpreter penalty AND drops peak container RAM from `4.0 GiB` down to `~2.6 GiB` — bringing effective throughput at `concurrency=2` back toward **`~27 s/submission` (~3.3 hours for 450 submissions)**.
- **Hardware Floor Ceiling on This Box:** At `~203%` CPU per container (~2 logical threads), a modest **6-core / 12-thread Ryzen 5 5500** tops out around **3 concurrent workers** (assuming ≥ 12–16 GiB free RAM) — roughly **~65–130 Mathlib submissions/hour** depending on whether `VerifyAudit` is interpreted or precompiled.

---

## 5. Category B — Structural Limits Established & Documented

### Limit B1: `Lean.importModules` Proof-Term Dependency Tampering (Placement 2 — Confirmed at Both Toy and Full Mathlib Scale)
- Confirmed on **both** a 2-file fixture (`0.69 s`) and **full Mathlib `Analysis.Section_2_2` against tampered `Section_2_1.olean`** (`task-1106`):
  - **Stage-1 (`Lean.importModules` + `ConstantInfo.type` equality):** Passed silently (`typeEq=true`) on corrupted `Chapter2.Nat.ge_refl`.
  - **`leanchecker Analysis.Section_2_2` (no `--fresh`):** Caught it immediately in **`6.91 s` (`rc=1`)** — `(kernel) let-declaration type mismatch 'h_tamper'` — in the exact same mode that passed both known-good Mathlib controls (`19.56 s`, `19.69 s`). *(Why the `6.91 s` vs. `19.56 s` asymmetry: rejection fails fast on the first mismatched declaration encountered during replay, whereas a passing run replays every declaration in the module.)*
- **Scope Rule & Trust Chain:** Stage-1-only cannot be called adversarial on multi-file repositories. Single-module `leanchecker` (no `--fresh`, `v4.28.0+`, `16–20 s` warm on Mathlib) belongs on the **synchronous path** for multi-file targets, with baseline integrity anchored in an immutable read-only mount (ideally a SHA-256-checksummable `squashfs` image).

### Limit B2: Cross-Exercise `sorryAx` Propagation in Textbook Repos (`N = 3` Live Tao Proofs Tested)
- `Nat.succ_eq_add_one` (`AXIOMS=[]`) and `Nat.ge_refl` (`AXIOMS=[propext]`) passed cleanly; `Nat.ge_trans` (referencing unfilled Exercise 2.2.1 `Nat.add_assoc`) compiled cleanly and reported **`AXIOMS=[propext, sorryAx]`** — independently reproducing **`robertylewis/lean4-autograder` open issue #17**.
- **Policy Decision:** Keep `sorryAx` banned globally; for textbook coursework adopt **accepted-with-annotation against stencil-declared prerequisites** (`sorryAx` traceable strictly to a declared prior exercise is annotated; `sorryAx` anywhere else remains rejected).


### Limit B3: Multi-`sorry` `calc` Blocks (Structural Span-Lock Limit)
- Real introductory textbooks (*Mathematics in Lean*, `MIL/C02_Basics/S01_Calculating.lean` — Chapter 2, i.e., week one or two of an intro course, where students start rather than an exotic edge case) place **multiple `sorry` holes inside a single `calc` proof block** (one declaration, multiple independent proof steps).
- Because Strict Span Lock anchors on a single top-level `:=` per declaration, a student can only be graded on the whole `calc` declaration at once — individual `sorry` sub-steps inside a single `calc` block cannot be locked independently without AST-level sub-span locking.
