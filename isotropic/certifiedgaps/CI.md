# Local run of the CertifiedGaps CI on the pull request

Branch `ladder-isotropic-jperp1` = LionSR/CertifiedGaps @ 52ddcdc + `patches/000*.patch` (three commits; the first it squashes the seven commits tested below and an eighth that only extends `check.jl --full`: exact moment identities on every spectrum, Lean-form dense traces at n = 4, 6, and the trial formula against the literal MPS vector at L = 4, 6). The final commit passes `check.jl`, `check.jl --full` (4 min 52 s) and `check_records.jl`; its content equals the tested branch except for those checker additions and the regenerated certificate (identical data). Commit 0002 adds `Models/HeisenbergLadderSanity.lean` (sanity lemmas on the definition of the physical ladder); `lake build CertifiedGaps`, `#print axioms` (standard axioms only) and the kernel replay of the new module pass. Commit 0003 adds `Models/HeisenbergLadderTrial.lean` and `Models/HeisenbergLadderTrialData.lean` (`gap_of_table_and_trial`: the trial state in Lean, reduced to one integer inequality); `lake build CertifiedGaps`, standard axioms and the kernel replay of both modules pass, and `python/check_trial_int.py` confirms the inequality in exact integers.
Every step of the three pull-request workflows was reproduced locally (Lean 4.36.0-rc1, Julia 1.12.7).

| Workflow / step | Result |
|---|---|
| **blueprint.yml** — `lake build` (default targets CertifiedGaps, SeedKernel, Leaderboard) | ✅ 6706 jobs |
| — `lake exe leaderboard_audit` | ✅ 53 Lean records |
| — `check_records.jl --lean-records` (schema, decimals, Lean agreement, sorry/axiom scan) | ✅ PASSED |
| **certificates.yml** — core package `Pkg.test()` | ✅ all testsets pass (131 + 20 groups) |
| — `code/lean/scripts/check_seeds.jl` | ✅ all ok |
| — leaderboard validator `Pkg.test()` | ✅ 60/60 (the commit regenerates the test fixture with the new record) |
| — `check_records.jl` | ✅ PASSED |
| — model `check.jl` for every model (triggered because the patches touch `code/lean/` and `code/tools/`) | ✅ all 15 pass: heisenberg_ladder_isotropic rc=0 19s heisenberg_ladder rc=0 17s blbq_haldane rc=0 66s cluster_chain rc=0 8s dimerized_heisenberg rc=0 29s heisenberg_staggered_field rc=0 14s spin1_dimerized rc=0 34s spin1_largeD rc=0 24s spin1_small_seed rc=0 9s tfim_free_fermions rc=0 7s tfim_longitudinal rc=0 16s two_leg_tfim rc=0 19s xy_field rc=0 7s spin2 rc=0 72s spin1 rc=0 42s |
| **kernel-check.yml** — build Leaderboard + the five audit targets | ✅ |
| — `KernelCheck.lean` replay of every built module, one process per module | ✅ 209 modules replayed, 0 failed (includes all SeedKernel modules, more than CI builds) |

Not run: docgen and the blueprint PDF/HTML compile (no Lean declarations referenced by the blueprint changed),
and the Jekyll home-page deploy (runs on pushes to main; records.yml is validated by check_records.jl).

Machine note: on 7 GB of RAM, three of Lu's existing SeedKernel spin-1 files must be built one at a time
(in a parallel build they are killed for memory, exit 137). GitHub runners are not affected the same way; the
patches do not touch these files.

One fix found by this run: the validator's test fixture `code/tools/leaderboard/test/lean_records.fixture.json`
must list every Lean record; the commit regenerates it with `lake exe leaderboard_audit` (other 52 records
byte-for-byte unchanged).

**Update 06 Dec (table widened).** Commit 0001 now carries a widened trace table: each enclosure is widened by 5·10⁻⁹ and rounded outward to 9 decimals (`TABLE_MARGIN`, `TABLE_DIGITS` in `IsotropicLadder.jl`), so that a later, independent enclosure (an integer computation in Lean) can land inside the same table. The seed defects εs and εt, the seed data except the three capped masses, and the gap are unchanged. On the new HEAD (7b46d6f) the following were rerun and pass:
- `certify.jl` (3 min) and `check.jl --full`, with all nine fresh enclosures strictly inside the new table;
- `lake build CertifiedGaps` (6558 jobs), with `#print axioms gap_of_inputs` showing standard axioms only;
- the kernel replay of `HeisenbergLadderSeed` and `HeisenbergLadderGap`;
- `check_seeds.jl`, `leaderboard_audit` (53 records), `check_records.jl --lean-records` (PASSED) and the validator's `Pkg.test()`;
- `python/check_table.py` (the Python enclosures lie inside the new table).

The three patches apply to 52ddcdc and give a tree identical to the tested branch.

**Update 07 Dec (pull request trimmed to two commits).** The pull request is now e15c150 + 244dda3 (`patches/`). The trial commit moved to `followup/` (it applies on top, unchanged). On 244dda3: `lake build CertifiedGaps Leaderboard` (6623 jobs), `leaderboard_audit` (53 records), `check_records.jl --lean-records` (PASSED), and `#print axioms gap_of_inputs` (standard axioms only) pass. The Julia and data files are identical to the tested state.

**Update 08 Dec (opened as #134).** The pull request is 0ee9b0c + 29f019e (trees identical to e15c150 + 244dda3) plus 718f67b, which sets `pr: 134` in `records.yml` (`patches/0003-*.patch`; the same format as the other rows).
