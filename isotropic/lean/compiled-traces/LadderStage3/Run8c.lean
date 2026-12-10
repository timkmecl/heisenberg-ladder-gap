/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import LadderStage3.FastRep

/-! # Compiled runs: n = 8, twist C (the largest: about 2-3 h, 8-10 GB)

Each `native_decide` adds one axiom recording that the compiled evaluation returned `true`. -/

namespace CertifiedGaps.HeisenbergLadder.Stage3

theorem run_8_2 : packedTotalLF 8 2 = some 29547598622981903328638503992810263896 := by native_decide

end CertifiedGaps.HeisenbergLadder.Stage3
