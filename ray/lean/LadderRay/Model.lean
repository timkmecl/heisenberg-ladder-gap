/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import CertifiedGaps.Models.HeisenbergLadderSeed
import CertifiedGaps.Transfer.OpenSingleSite
import LadderRay.LogConvex
import LadderRay.Basic

/-!
# The ladder as an affine family in the coupling

The twisted ladder of `HeisenbergLadderTwisted` splits as `H_L(J⊥, R) = H_leg(R) + J⊥ H_rung`
(`physicalTwisted_eq`). The two forms of the ray are the affine families
* `J` form: `H_leg(R) + x H_rung` (`x = J⊥`), and
* `ε` form: `H_rung + x H_leg(R)` (`x = ε`), with `H_rung + ε H_leg = ε H(1/ε)` for `ε ≠ 0`
  (`epsFamily_eq_smul`), so `Tr e^{-β H^ε} = Tr e^{-βε H(1/ε)}` (`gibbsTrace_eps`).
-/

open Matrix Finset Real

namespace CertifiedGaps.HeisenbergLadder.Ray

open CertifiedGaps.HeisenbergLadder.Magic SpinOneHeisenberg SpinHalf
open scoped Kronecker

/-- The three twists `1`, `P = R_z(π)`, `C = R_z(2π/3)`. -/
noncomputable def twist : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := ![1, pRot, cRot]

/-- The leg part of the twisted ladder. -/
noncomputable def Hleg (R : Matrix (Fin 3) (Fin 3) ℝ) (L : ℕ) :
    Matrix (Fin L → Fin 2 × Fin 2) (Fin L → Fin 2 × Fin 2) ℂ :=
  twistedRingHamiltonian (legRotExchange 1) (legRotExchange R) L

/-- The rung part `∑ⱼ S_{1,j} · S_{2,j}`. -/
noncomputable def Hrung (L : ℕ) : Matrix (Fin L → Fin 2 × Fin 2) (Fin L → Fin 2 × Fin 2) ℂ :=
  siteSum (rungExchangeC 1) L

theorem Hleg_isHermitian (R : Matrix (Fin 3) (Fin 3) ℝ) (L : ℕ) : (Hleg R L).IsHermitian :=
  twistedRingHamiltonian_isHermitian (legRotExchange_isHermitian 1)
    (legRotExchange_isHermitian R) L

theorem rungExchangeC_isHermitian (J : ℝ) : (rungExchangeC J).IsHermitian := by
  change (rungExchangeC J)ᴴ = rungExchangeC J
  rw [rungExchangeC, conjTranspose_smul, conjTranspose_sum, Complex.star_def, Complex.conj_ofReal]
  simp only [conjTranspose_kronecker, (spinHalf_isHermitian _).eq]

theorem Hrung_isHermitian (L : ℕ) : (Hrung L).IsHermitian :=
  siteSum_isHermitian (rungExchangeC_isHermitian 1) L

theorem rungExchangeC_eq (J : ℝ) : rungExchangeC J = (J : ℂ) • rungExchangeC 1 := by
  simp [rungExchangeC]

theorem siteSum_smul (c : ℂ) {d : Type} [DecidableEq d] (A : Matrix d d ℂ) (L : ℕ) :
    siteSum (c • A) L = c • siteSum A L := by
  simp only [siteSum, Finset.smul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have := SingleSite.siteOp_sum_smul (κ := Unit) j (fun _ ↦ c) (fun _ ↦ A)
  simpa using this

/-- The twisted ladder is the `J` form of the affine family. -/
theorem physicalTwisted_eq (J : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (L : ℕ) :
    physicalTwisted J R L = affineFamily (Hleg R L) (Hrung L) J := by
  rw [physicalTwisted, affineFamily, Hleg, Hrung, rungExchangeC_eq, siteSum_smul]

/-- The affine family of a mode at twist `g`, length `L` and coupling `x`. -/
noncomputable def family : Mode → Fin 3 → (L : ℕ) → ℝ →
    Matrix (Fin L → Fin 2 × Fin 2) (Fin L → Fin 2 × Fin 2) ℂ
  | .J, g, L, x => affineFamily (Hleg (twist g) L) (Hrung L) x
  | .eps, g, L, x => affineFamily (Hrung L) (Hleg (twist g) L) x

theorem family_isHermitian (m : Mode) (g : Fin 3) (L : ℕ) (x : ℝ) :
    (family m g L x).IsHermitian := by
  cases m
  · exact affineFamily_isHermitian (Hleg_isHermitian _ _) (Hrung_isHermitian _) x
  · exact affineFamily_isHermitian (Hrung_isHermitian _) (Hleg_isHermitian _ _) x

/-- The log-partition function of a family, convex in the coupling. -/
noncomputable def logZ (m : Mode) (g : Fin 3) (L : ℕ) (β x : ℝ) : ℝ :=
  log (gibbsTrace (family m g L x) β)

theorem convexOn_logZ (m : Mode) (g : Fin 3) (L : ℕ) (β : ℝ) :
    ConvexOn ℝ Set.univ (logZ m g L β) := by
  cases m
  · exact convexOn_logGibbsTrace (Hleg_isHermitian _ _) (Hrung_isHermitian _) β
  · exact convexOn_logGibbsTrace (Hrung_isHermitian _) (Hleg_isHermitian _ _) β

/-- The Gibbs trace of a real multiple. -/
theorem gibbsTrace_smul {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (c β : ℝ) :
    gibbsTrace ((c : ℂ) • H) β = gibbsTrace H (β * c) := by
  rw [gibbsTrace, gibbsTrace, smul_smul]
  congr 4
  push_cast
  ring

/-- `H_rung + ε H_leg = ε H(1/ε)` for `ε ≠ 0`. -/
theorem epsFamily_eq_smul {ε : ℝ} (hε : ε ≠ 0) (R : Matrix (Fin 3) (Fin 3) ℝ) (L : ℕ) :
    affineFamily (Hrung L) (Hleg R L) ε = (ε : ℂ) • physicalTwisted (1 / ε) R L := by
  rw [physicalTwisted_eq, affineFamily, affineFamily, smul_add, smul_smul]
  have : (ε : ℂ) * ((1 / ε : ℝ) : ℂ) = 1 := by
    push_cast; exact mul_one_div_cancel (by exact_mod_cast hε)
  rw [this, one_smul, add_comm]

/-- The traces of the `ε` form are traces of the physical ladder at `J⊥ = 1/ε`, `β ε`. -/
theorem gibbsTrace_eps {ε : ℝ} (hε : ε ≠ 0) (g : Fin 3) (L : ℕ) (β : ℝ) :
    gibbsTrace (family .eps g L ε) β = physicalTwistedZ (1 / ε) (twist g) L (β * ε) := by
  rw [family, epsFamily_eq_smul hε, gibbsTrace_smul]
  rfl

/-- The traces of the `J` form are the physical traces. -/
theorem gibbsTrace_J (J : ℝ) (g : Fin 3) (L : ℕ) (β : ℝ) :
    gibbsTrace (family .J g L J) β = physicalTwistedZ J (twist g) L β := by
  rw [family, ← physicalTwisted_eq]
  rfl

end CertifiedGaps.HeisenbergLadder.Ray
