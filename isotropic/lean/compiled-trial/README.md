# The trial inequality by a compiled run (optional)

The patches in `../../certifiedgaps/patches` and `../../certifiedgaps/followup` prove the gap theorem in Lean from two inputs, the trace table
(`Magic.LadderTable`) and the trial inequality (`Trial.TrialInequality`), using only the standard
axioms. This directory discharges the second input inside Lean, at the cost of trusting the Lean
compiler. It is kept out of the patches so that the theorems in CertifiedGaps stay kernel-only.

## What it proves

```lean
theorem trialInequality : TrialInequality                       -- LadderCompiledRun.lean
theorem gap_of_table (htab : Magic.LadderTable) {L : ℕ} (hL : 32 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum 1 L) (Real.log 17.15473 / (99 / 5))
```

`#print axioms` lists `propext`, `Classical.choice`, `Quot.sound` and
`trialInequality._native.native_decide.ax_1_1`. The last one is the axiom `native_decide` adds (in
this Lean version) to record that the compiled run of `LadderEval.check` returned `true`. The bridge
`trialInequality_of_check : check = true → TrialInequality` uses the standard axioms only.

## Files

- `eval/` is the package `ladder_eval`. It uses core Lean only, without Mathlib, and is precompiled to native code.
  - `LadderEval/Data.lean` holds a copy of the 64-rung MPS tensors.
  - `LadderEval.lean` computes `Tr (T³⁰ O)` and `Tr T³²` with integer arrays, and `check`, which compares them.
- `LadderCompiled.lean` proves that these arrays are the matrices of `HeisenbergLadderTrial.lean` and
  that `check = true` implies `TrialInequality`. It is checked by the kernel and uses no
  `native_decide`. The data copy is covered too, because `rawA_eq` and `rawB_eq` prove it equal to the data in CertifiedGaps.
- `LadderCompiledRun.lean` runs `check` by `native_decide`.

None of `eval/` needs to be read or trusted, since `LadderCompiled.lean` proves what it computes. What is trusted
is the compiler, which runs it correctly.

## Running

```sh
# a CertifiedGaps checkout at 52ddcdc with patches/0001-0002 and followup/0003 applied (see ../README.md)
sh setup.sh /path/to/CertifiedGaps
cd /path/to/CertifiedGaps
lake build LadderCompiledRun
```

`setup.sh` copies the two Lean files into `code/lean`, adds `ladder_eval` and the library
`LadderCompiled` to `lakefile.toml`, and runs `lake update ladder_eval`. Do not commit these changes
to CertifiedGaps.

On a 2-core container with 7 GB of RAM, `LadderCompiled` took about 18 min to build and
`LadderCompiledRun` about 18 min, almost all of it the run itself. Memory use stayed under 1 GB.
The same number is checked in about a minute by `../../python/check_trial_int.py` (python-flint,
exact integers).
