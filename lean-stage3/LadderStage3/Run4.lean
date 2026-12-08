/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import LadderStage3.FastRep

/-! # Compiled runs: n = 4

Each `native_decide` adds one axiom recording that the compiled evaluation returned `true`. -/

namespace CertifiedGaps.HeisenbergLadder.Stage3

theorem run_4_0 : packedTotalLF 4 0 = some 231388388198630723366449929100467682882134356342 := by native_decide

theorem run_4_1 : packedTotalLF 4 1 = some 10680281044292459022472014760692925949577621284 := by native_decide

theorem run_4_2 : packedTotalLF 4 2 = some 27296025786368597245608413882339971311752137548 := by native_decide

end CertifiedGaps.HeisenbergLadder.Stage3
