/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import LadderStage3.Totals
import LadderCompiledRun

/-!
# The gap theorem with both inputs discharged

Needs `../lean-compiled` set up as well. Besides the standard axioms, `#print axioms` lists the
ten `native_decide` axioms: nine runs of the totals and the trial check.
-/

namespace CertifiedGaps.HeisenbergLadder.Stage3

/-- **The spectral gap of the isotropic ladder**, for every even `L ≥ 32`. -/
theorem ladder_gap {L : ℕ} (hL : 32 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum 1 L) (Real.log 17.15473 / (99 / 5)) :=
  gap_of_trial LadderCompiled.trialInequality hL hLe

end CertifiedGaps.HeisenbergLadder.Stage3

#print axioms CertifiedGaps.HeisenbergLadder.Stage3.ladder_gap
