# Stage 3: the trace table from nine integer totals

`LadderStage3/` replaces the numerical trace table by an explicit integer computation. The main
theorem (`Final.lean`) uses only the standard axioms (`propext`, `Classical.choice`,
`Quot.sound`):

```lean
theorem gap_of_totals_and_trial (h : LadderTotals ladderW) (ht : Trial.TrialInequality)
    {L : ℕ} (hL : 32 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum 1 L) (Real.log 17.15473 / (99 / 5))
```

Both hypotheses are statements about explicit integer computations:

* `LadderTotals ladderW`: for `n = 4, 6, 8` and the twists `1, P, C`, the integer recursion
  `z ← ⌊B z / 128⌋ + q_j e_ρ` (`B = α I - 8 H_n(g)` over `ℤ[ω]`, `q_j = ⌊2⁹² p_j⌋`) summed over the
  orbit representatives gives the nine numbers `ladderW` (`hornerTotal`, `Table.lean`).
* `TrialInequality`: the trial-state inequality of `../certifiedgaps/followup` (checked by
  `../python/check_trial_int.py` or compiled in `../lean-compiled/`).

Lean proves everything in between: `8 H_n(g)` over `ℤ[ω]` is the twisted physical ladder
(`Ints`), the energy bounds (`Energy`, weighted Schur test), the Horner and Poisson error
(`Column`), equal column norms along the symmetry orbits (`Symm`), the rational enclosure of
each shifted trace and its position inside the table (`Table`, `Final`, by `decide +kernel`),
and that Lu's packed big-integer evaluator computes the same totals (`Band`, `Packed`).

## Checking `LadderTotals`

`totals.jl` (Julia, exact `Int128`, about 150 lines, written independently of the Lean code)
computes the nine totals from the definitions listed at its top:

```sh
julia totals.jl 4 6     # under a minute
julia totals.jl 8 0     # 15 min each for g = 0, 1; 70 min for g = 2; at most 3.5 GB
```

At `n = 4` its totals agree digit by digit with Lean's own evaluation of `packedTotalL`.
What must be trusted is that `totals.jl` computes `hornerTotal` as defined in Lean (`Ints.lean`:
`ex2`, `legE`, `bondE`, `ringE`; `Column.lean`: `thermalDiag`, `thermalMatrix`, `thermalCoeff`,
`thermalColumn`; `Symm.lean`: `ladderRep`; `Table.lean`: `hornerTotal`).

## The totals by compiled runs

`LadderTotals ladderW` is also proved inside Lean, at the cost of trusting the Lean compiler.
`packedeval/` is a Mathlib-free copy of Lu's packed evaluator, precompiled to native code, plus
`repNumF`, the orbit representative computed on state numbers. `Fast.lean` and `FastRep.lean`
prove every copy equal to its original, so `packedTotalLF n g = packedTotalL n g`.
`Assemble.lean` proves `ladderTotals_of_runs`: the nine evaluations `packedTotalLF n g = some W`
give `LadderTotals ladderW` (standard axioms only). The files `Run4`, `Run6`, `Run8a`, `Run8b` and
`Run8c` prove those evaluations with `native_decide`, one theorem per total, and `Totals.lean`
plugs them in:

```lean
theorem ladderTotals : LadderTotals ladderW                         -- Totals.lean
theorem gap_of_trial (ht : Trial.TrialInequality) {L : ℕ} (hL : 32 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum 1 L) (Real.log 17.15473 / (99 / 5))
theorem ladder_gap {L : ℕ} (hL : 32 ≤ L) (hLe : Even L) :           -- Gap.lean
    GapGT (physicalSpectrum 1 L) (Real.log 17.15473 / (99 / 5))
```

`ladder_gap` also uses the compiled trial check of `../lean-compiled` (set that up too). Its
axioms are the standard three and ten `native_decide` axioms, one per compiled run.

Run times on a 2-core container with 7 GB of RAM: `Run4` a few seconds, `Run6` about 3.5 min,
`Run8a` (twist 1) and `Run8b` (twist P) about 1 h 50 min each at 5.7 GB. `Run8c` (twist C, a
complex recursion on twice as many rows) did not fit in 7 GB; it needs an estimated 3–5 h and
10–12 GB. Lake runs independent modules in parallel, so on a machine with less than about
24 GB build the three 8-rung files one at a time (see Building).

The kernel does not run any of these evaluations, so each run adds an axiom
`run_n_g._native.native_decide.ax_1_1`, recording that the compiled code returned `true`.
`#print axioms` at the end of `Totals.lean` and `Gap.lean` lists them.

## Building

```sh
sh setup.sh /path/to/CertifiedGaps        # checkout with patches 0001-0002 and followup 0003
cd /path/to/CertifiedGaps
lake build LadderStage3.Final LadderStage3.Assemble   # kernel-only part
lake build LadderStage3.Run4 LadderStage3.Run6       # minutes
lake build LadderStage3.Run8a                        # about 2 h each,
lake build LadderStage3.Run8b                        # one at a time
lake build LadderStage3.Run8c                        # the largest: 3-5 h, 10-12 GB
lake build LadderStage3.Totals                       # assembles; seconds once the runs are built
lake build LadderStage3.Gap                          # needs ../lean-compiled set up as well
```

The kernel-only part is about 1810 lines in nine files (with `Assemble.lean`); the compiled layer adds about 410 lines in `Fast`, `FastRep`, the five run files, `Totals` and `Gap`, plus 130 in `packedeval/`; the kernel-only part builds in a few minutes, and the kernel replay of its modules passes. `setup.sh` changes the lakefile and manifest of the checkout; do not commit them there.
