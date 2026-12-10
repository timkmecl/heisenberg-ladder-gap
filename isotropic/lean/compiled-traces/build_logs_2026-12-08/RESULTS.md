# Stage 3 completed: the full gap theorem built on one machine (08 Dec 2026)

> Note (09 Dec 2026): written before the repository was reorganized. `lean-stage3/` is now
> `isotropic/lean/compiled-traces/` and `lean-compiled/` is now `isotropic/lean/compiled-trial/`.

## What's new

Until today, Stage 3 (`lean-stage3/`) was verified only in pieces. Run4, Run6, Run8a and Run8b
passed in the 7 GB container. **Run8c (the 8-rung ring, twist C = R_z(2π/3)) did not fit in
memory**, and `Totals` and `Gap` had only been elaborated with `run_8_2` stubbed by an axiom.

Today, on one machine and from a clean checkout:

1. **Run8c passed.** `run_8_2 : packedTotalLF 8 2 = some 29547598622981903328638503992810263896`
   is proved by `native_decide`, so the compiled twist-C total equals the Julia number.
2. **All nine totals were rebuilt on this machine** (Run4, Run6, Run8a, Run8b, Run8c), and
   `ladderTotals : LadderTotals ladderW` builds with real runs, no stubs.
3. **`ladder_gap` builds**, together with the compiled trial check (`lean-compiled/`). It is the
   gap for every even L ≥ 32 with **no hypotheses**:

   ```lean
   theorem ladder_gap {L : ℕ} (hL : 32 ≤ L) (hLe : Even L) :
       GapGT (physicalSpectrum 1 L) (Real.log 17.15473 / (99 / 5))
   ```

   `#print axioms` (in `logs/final.log`):

   ```
   propext, Classical.choice, Quot.sound,
   CertifiedGaps.LadderCompiled.trialInequality._native.native_decide.ax_1_1,
   CertifiedGaps.HeisenbergLadder.Stage3.run_4_0 … run_4_2 ._native.native_decide.ax_1_1,
   CertifiedGaps.HeisenbergLadder.Stage3.run_6_0 … run_6_2 ._native.native_decide.ax_1_1,
   CertifiedGaps.HeisenbergLadder.Stage3.run_8_0 … run_8_2 ._native.native_decide.ax_1_1
   ```

   That is the standard three plus **ten `native_decide` axioms**: the nine trace totals and the
   trial inequality. There is no `sorryAx`. **So the whole theorem, trace table and trial state
   included, is proved in Lean, trusting only the Lean compiler for those ten evaluations.**
   `gap_of_trial` (in `Totals.lean`) has the same list minus the trial axiom.

## Timings and memory

| Build step | Wall time | `native_decide` / file time | Peak RSS |
|---|---|---|---|
| `LadderStage3.Run8c` (twist C), incl. first build of all dependencies | 3:16:07 | 11,603 s (3 h 13 min) | 13.9 GB |
| `LadderStage3.Run8a` (twist 1) | 1:02:36 | 3,755 s | 8.4 GB |
| `LadderStage3.Run8b` (twist P) | 1:07:07 | 4,025 s | 8.5 GB |
| `Totals` + `LadderCompiledRun` + `Gap` (incl. Run4, Run6, `lean-compiled`) | 0:38:49 | Run4 10 s, Run6 207 s, LadderCompiled 796 s, LadderCompiledRun 753 s, Gap 767 s | 3.6 GB |

Total compute: about 6 h 05 min. No swap was used in any step.

Compared with the earlier estimates:
- **Run8c** used 13.9 GB, more than the 10–12 GB estimate. It rose in the first ~20 min and then
  stayed flat. It needs a machine with about 16 GB free for Lean, so 7 GB was never going to be
  enough.
- **Run8a/b** ran in about 1 h each, against 1 h 50 min in the 2-core container. Their peak was
  8.4 GB here against 5.7 GB there, presumably because of a different allocator or page cache
  behaviour on the larger machine.
- The **`lean-compiled` modules** took 13 min each, against about 18 min each before.

## Setup

- **Machine:** Intel Core Ultra 7 258V (8 cores), 32 GB RAM. Windows 11 with WSL2 Ubuntu 26.04.1
  LTS (kernel 6.6.87.2), WSL capped at 25 GB RAM + 8 GB swap.
- **Lean:** 4.36.0-rc1 (commit c9afcddf), via elan; Mathlib from `lake exe cache get`.
- **Checkout:** fresh clone of `LionSR/CertifiedGaps` at `52ddcdc`, plus
  `certifiedgaps/patches/0001`, `0002` and `certifiedgaps/followup/0003` applied with `git am`
  (local commits 9827876, 7c3deda, 7385b77; same content as the PR branch).
- `sh lean-stage3/setup.sh .` and `sh lean-compiled/setup.sh .` were run on it: this is the
  **first end-to-end test of both setup scripts on a fresh checkout**. The lakefile diff they
  produce is in `logs/setup_diff_and_hashes.txt`.
- **Files built = files in this repository.** The SHA-256 of all 18 `LadderStage3/*.lean`, both
  `lean-compiled/*.lean`, `packedeval/PackedEval.lean` and `eval/LadderEval.lean` in the build
  checkout equal those in `lean-stage3/` and `lean-compiled/` here (repo at 3c511b1, clean).

## Warnings in the logs (none affect the result)

- `native_decide is not allowed in mathlib`, long lines, deprecated `dif_pos`, a multi-goal
  `rfl` in `FastRep.lean:89`, and the "module system" import notes: all style linters.
- Six `declaration uses sorry` warnings, all in Lu's files and unchanged since `52ddcdc`:
  `Heisenberg/Main.lean` (4), `Models/SpinOneLargeD.lean` (1) and `Models/HeisenbergLadder.lean:83`,
  which holds his `seeds` for the J⊥ ≥ 2.49 points, not ours. These files are built because they
  are imported, but `ladder_gap` uses none of them: its axiom list contains no `sorryAx`.

## Incidents during the run

- The first `lake exe cache get` filled C: (6 GB free), and WSL returned I/O errors. After freeing
  space, `lake exe cache get!` re-downloaded the damaged Mathlib files. No build output was
  affected: the builds started only after the cache was complete.

## Files in `logs/`

| File | Content |
|---|---|
| `run8c.log` | `lake build LadderStage3.Run8c` (also the first build of all dependencies) with `/usr/bin/time -v` |
| `Run8a.log`, `Run8b.log` | `lake build LadderStage3.Run8a` / `Run8b` with `/usr/bin/time -v` |
| `final.log` | `lake build LadderStage3.Totals LadderCompiledRun LadderStage3.Gap`, incl. both `#print axioms` outputs |
| `full_build.log` | Start/exit times of the last three steps |
| `setup_diff_and_hashes.txt` | Lakefile changes made by the two setup scripts; hashes of the two evaluator packages |

## Follow-ups

Done (08 Dec 2026): `private/HANDOFF.md` §3g and the run-time paragraph of `lean-stage3/README.md` are
updated, and these logs are stored in the repository. `EMAIL_DRAFT.md` can now be sent: its condition
("only after Run8c passes") is met.
