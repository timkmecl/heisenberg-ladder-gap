/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import LadderStage3.FastRep

/-! # Compiled runs: n = 8, twist 1

Each `native_decide` adds one axiom recording that the compiled evaluation returned `true`. -/

namespace CertifiedGaps.HeisenbergLadder.Stage3

theorem run_8_0 : packedTotalLF 8 0 = some 43304389770233819300056199179881265380 := by native_decide

end CertifiedGaps.HeisenbergLadder.Stage3
