/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import LadderStage3.Packed
import CertifiedGaps.Models.HeisenbergLadderTrial

/-!
# The gap from two integer statements

The nine integer totals `ladderW n g` (`n = 4, 6, 8`, twists `1, P, C`) give rational
enclosures inside the trace table (`ladderTotalsInside`, checked by the kernel), so
`LadderTotals ladderW` implies `LadderTable` (`ladderTable_of_ladderTotals`). With the trial
inequality this gives the gap (`gap_of_totals_and_trial`): every input of the theorem is now one
of two explicit integer computations,

* `LadderTotals ladderW`: the integer Horner recursion of `8 H_n(g)` (`hornerTotal`) produces the
  nine numbers below;
* `TrialInequality`: `100000 Tr(T³⁰ O) < -924856 Tr T³²` for the integer trial tensors.

Both are checked outside the kernel: the totals by the compiled packed evaluator
(`packedTotalL`, `ladderTotals_of_packed`) or by any program that runs the recursion, the trial
inequality by version B or `python/check_trial_int.py`.
-/

namespace CertifiedGaps.HeisenbergLadder.Stage3

open Magic

/-- **The nine integer totals** `W_{n,g} = ∑_ρ ν_ρ ∑_w |z_ρ(w)|²`. -/
def ladderW : ℕ → Fin 3 → ℕ
  | 4 => ![231388388198630723366449929100467682882134356342,
      10680281044292459022472014760692925949577621284,
      27296025786368597245608413882339971311752137548]
  | 6 => ![2073536952015363134760593666143875609393926,
      640699054678211231449836623299078678804692,
      889939315952276914715209626709594416551148]
  | 8 => ![43304389770233819300056199179881265380,
      25718971709257406774718384688724565324,
      29547598622981903328638503992810263896]
  | _ => ![0, 0, 0]

/-- The enclosures of the nine totals lie strictly inside the table. -/
theorem ladderTotalsInside : TotalsInside ladderW := by
  unfold TotalsInside
  decide +kernel

/-- **The trace table from the nine integer totals.** -/
theorem ladderTable_of_ladderTotals (h : LadderTotals ladderW) : LadderTable :=
  ladderTable_of_totals h ladderTotalsInside

/-- **The gap from two integer statements**: the nine totals and the trial inequality. -/
theorem gap_of_totals_and_trial (h : LadderTotals ladderW) (ht : Trial.TrialInequality) {L : ℕ}
    (hL : 32 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum 1 L) (Real.log 17.15473 / (99 / 5)) :=
  Trial.gap_of_table_and_trial (ladderTable_of_ladderTotals h) ht hL hLe

end CertifiedGaps.HeisenbergLadder.Stage3

#print axioms CertifiedGaps.HeisenbergLadder.Stage3.gap_of_totals_and_trial
