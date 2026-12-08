/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import LadderStage3.FastRep

/-! # Compiled runs: n = 6

Each `native_decide` adds one axiom recording that the compiled evaluation returned `true`. -/

namespace CertifiedGaps.HeisenbergLadder.Stage3

theorem run_6_0 : packedTotalLF 6 0 = some 2073536952015363134760593666143875609393926 := by native_decide

theorem run_6_1 : packedTotalLF 6 1 = some 640699054678211231449836623299078678804692 := by native_decide

theorem run_6_2 : packedTotalLF 6 2 = some 889939315952276914715209626709594416551148 := by native_decide

end CertifiedGaps.HeisenbergLadder.Stage3
