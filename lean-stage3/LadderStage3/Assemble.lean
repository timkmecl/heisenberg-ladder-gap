/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import LadderStage3.Final
import LadderStage3.FastRep

/-!
# The totals from the evaluations of `packedTotalLF`

`ladderTotals_of_runs` takes the nine evaluations as hypotheses and uses the standard axioms
only; `Totals.lean` supplies them by `native_decide`.
-/

namespace CertifiedGaps.HeisenbergLadder.Stage3

/-- The nine totals from the nine evaluations of `packedTotalLF`. -/
theorem ladderTotals_of_runs
  (run_4_0 : packedTotalLF 4 0 = some 231388388198630723366449929100467682882134356342)
  (run_4_1 : packedTotalLF 4 1 = some 10680281044292459022472014760692925949577621284)
  (run_4_2 : packedTotalLF 4 2 = some 27296025786368597245608413882339971311752137548)
  (run_6_0 : packedTotalLF 6 0 = some 2073536952015363134760593666143875609393926)
  (run_6_1 : packedTotalLF 6 1 = some 640699054678211231449836623299078678804692)
  (run_6_2 : packedTotalLF 6 2 = some 889939315952276914715209626709594416551148)
  (run_8_0 : packedTotalLF 8 0 = some 43304389770233819300056199179881265380)
  (run_8_1 : packedTotalLF 8 1 = some 25718971709257406774718384688724565324)
  (run_8_2 : packedTotalLF 8 2 = some 29547598622981903328638503992810263896) :
    LadderTotals ladderW := by
  apply ladderTotals_of_packed
  intro n hn g
  rw [← packedTotalLF_eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl <;> fin_cases g
  · exact run_4_0.trans rfl
  · exact run_4_1.trans rfl
  · exact run_4_2.trans rfl
  · exact run_6_0.trans rfl
  · exact run_6_1.trans rfl
  · exact run_6_2.trans rfl
  · exact run_8_0.trans rfl
  · exact run_8_1.trans rfl
  · exact run_8_2.trans rfl

end CertifiedGaps.HeisenbergLadder.Stage3

#print axioms CertifiedGaps.HeisenbergLadder.Stage3.ladderTotals_of_runs
