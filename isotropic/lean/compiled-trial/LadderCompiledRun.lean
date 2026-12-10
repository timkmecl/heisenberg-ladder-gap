/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import LadderCompiled

/-! # The trial inequality by a compiled run

`native_decide` evaluates `LadderEval.check` with the compiled evaluator. This adds one axiom,
`trialInequality._native.native_decide.ax_1_1`, which records that the compiled run returned `true`:
the result trusts the Lean compiler as well as the kernel. -/

namespace CertifiedGaps.LadderCompiled

open HeisenbergLadder HeisenbergLadder.Trial

theorem trialInequality : TrialInequality :=
  trialInequality_of_check (by native_decide)

/-- The gap theorem with the trial state discharged; the trace table remains a hypothesis. -/
theorem gap_of_table (htab : Magic.LadderTable) {L : ℕ} (hL : 32 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum 1 L) (Real.log 17.15473 / (99 / 5)) :=
  gap_of_table_and_trial htab trialInequality hL hLe

end CertifiedGaps.LadderCompiled

#print axioms CertifiedGaps.LadderCompiled.trialInequality
#print axioms CertifiedGaps.LadderCompiled.gap_of_table
