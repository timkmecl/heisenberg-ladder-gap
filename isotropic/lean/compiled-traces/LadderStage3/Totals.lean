/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import LadderStage3.Assemble
import LadderStage3.Run4
import LadderStage3.Run6
import LadderStage3.Run8a
import LadderStage3.Run8b
import LadderStage3.Run8c

/-!
# The nine totals from the compiled runs

`ladderTotals` collects the nine `native_decide` runs; `gap_of_trial` leaves only the trial
inequality as a hypothesis. The axioms are the standard three and the nine
`run_n_g._native.native_decide.ax_1_1`.
-/

namespace CertifiedGaps.HeisenbergLadder.Stage3

theorem ladderTotals : LadderTotals ladderW :=
  ladderTotals_of_runs run_4_0 run_4_1 run_4_2 run_6_0 run_6_1 run_6_2 run_8_0 run_8_1 run_8_2

/-- The gap theorem with the trace table discharged; the trial inequality remains a hypothesis. -/
theorem gap_of_trial (ht : Trial.TrialInequality) {L : ℕ} (hL : 32 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum 1 L) (Real.log 17.15473 / (99 / 5)) :=
  gap_of_totals_and_trial ladderTotals ht hL hLe

end CertifiedGaps.HeisenbergLadder.Stage3

#print axioms CertifiedGaps.HeisenbergLadder.Stage3.gap_of_trial
