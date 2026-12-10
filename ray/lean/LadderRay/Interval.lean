/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import LadderRay.Seed

/-!
# The gap on one interval

**Theorem** (`RayInterval.gap_J`, `RayInterval.gap_eps`). If the grid enclosures hold, the interval's trial
input holds and the decidable check `RayInterval.OK` passes, then
* (`J` form) for every `J⊥ ∈ [x₀, x₁]` and even `L ≥ 32`, `H_L(J⊥)` has gap `> gap`;
* (`ε` form) for every `ε ∈ [x₀, x₁]`, `ε > 0`, and even `L ≥ 32`, `H_L(1/ε)` has gap `> gap / ε`.

The proof: the interval table (`tableOK_sound`), the seed with the shift `a(x)` (`purities_shift`), the trial
eigenvalue from the Rayleigh bounds (`exists_eigenvalue_le`), and Lu's chain
(`RPRing.gapGT_of_chainCertificate`) for the magic ring of the coupling.
-/

open Real Finset Matrix

namespace CertifiedGaps.HeisenbergLadder.Ray

open CertifiedGaps CertifiedGaps.HeisenbergLadder.Magic

/-! ### The seed for traces of the physical ladder at a rescaled temperature -/

theorem twist_zero : twist 0 = 1 := rfl

/-- Sector form of the traces `Z g n β = Z_n(β s; J⊥, twist g)`. -/
theorem sectorApprox_scaled {J s β : ℝ} (hs : 0 < s) (hβ : 0 ≤ β) {Z : Fin 3 → ℕ → ℝ → ℝ}
    (hZ : ∀ g n β, Z g n β = physicalTwistedZ J (twist g) n (β * s)) (ns : Finset ℕ)
    (hns : ∀ n ∈ ns, 2 ≤ n) : SectorApprox SectorScheme.ion (fun g n ↦ Z g n β) ns := by
  refine (sectorApprox_ion J (mul_nonneg hβ hs.le) ns hns).congr fun g n hn ↦ ?_
  have hn1 : n ≠ 1 := by have := hns n hn; omega
  fin_cases g
  · show _ = Z 0 n β
    rw [hZ]; exact (physicalTwistedZ_one J hn1 _).symm
  · show _ = Z 1 n β
    rw [hZ]; exact (physicalTwistedZ_pRot J hn1 _).symm
  · show _ = Z 2 n β
    rw [hZ]; exact (physicalTwistedZ_cRot J hn1 _).symm

theorem boltzmannRep_scaled {J s : ℝ} (R : Matrix (Fin 3) (Fin 3) ℝ) (n : ℕ) :
    BoltzmannRep fun β ↦ physicalTwistedZ J R n (β * s) := by
  have h := physicalTwisted_isHermitian J R n
  refine ⟨_, inferInstance, fun i ↦ s * h.eigenvalues i, fun β ↦ ?_⟩
  change gibbsTrace (physicalTwisted J R n) (β * s) = _
  rw [gibbsTrace_eq_sum h]
  refine sum_congr rfl fun i _ ↦ ?_
  ring_nf

theorem liftBeta_pos {C : LiftedSeed} (hC : C.Valid) : (0 : ℝ) < C.liftBeta := by
  obtain ⟨-, -, ⟨-, -, -, -, -, hβ, hj, hjl⟩, -⟩ := hC
  have : (0 : ℚ) < C.liftBeta := by
    simp only [LiftedSeed.liftBeta]
    have hj' : (0 : ℚ) < C.j := by exact_mod_cast (show 0 < C.j by omega)
    have hl' : (0 : ℚ) < C.l := by exact_mod_cast (show 0 < C.l by omega)
    positivity
  exact_mod_cast this

/-- **Gap from a seed.** For traces `Z g n β = Z_n(β s; J⊥, twist g)` obeying the shifted table at `b₀`,
a trial eigenvalue, valid seed data and a valid chain whose first defects dominate the seed's,
every even `L ≥ 32` has gap `> log r / (β s)` with `β` the lifted inverse temperature. -/
theorem gap_of_seed {J s : ℝ} (hs : 0 < s) {C : LiftedSeed} (hC : C.Valid) (hκ0 : C.kappa = 0)
    (hk : C.k = 16) {Z : Fin 3 → ℕ → ℝ → ℝ}
    (hZ : ∀ g n β, Z g n β = physicalTwistedZ J (twist g) n (β * s)) (κ : ℝ)
    (htab : C.table.HoldsStrict (fun g n ↦ shiftedTrace C.beta κ n (Z g n C.beta)))
    {ι : Type*} [Fintype ι] (En : ι → ℝ) (hE : ∀ β, Z 0 64 β = ∑ i, exp (-(β * En i)))
    (htrial : ∃ i, En i < -(κ * 64)) {c : ChainCertificate} (hc : c.Valid)
    (hs0 : C.spatialDefect ≤ c.sAt 0) (ht0 : C.thermalDefect ≤ c.tAt 0) {L : ℕ} (hL : 32 ≤ L)
    (hLe : Even L) : GapGT (physicalSpectrum J L) (log c.r / (C.liftBeta * s)) := by
  have hb0 : (0 : ℝ) ≤ C.beta := by
    obtain ⟨-, -, ⟨-, -, -, -, -, hβ, -⟩, -⟩ := hC
    exact_mod_cast hβ.le
  have hlb := liftBeta_pos hC
  have hns₀ : ∀ n ∈ C.lengths₀, 2 ≤ n := by
    obtain ⟨-, -, ⟨-, -, -, htl, hk2, -⟩, -⟩ := hC
    intro n hn
    simp only [LiftedSeed.lengths₀, mem_union, List.mem_toFinset, mem_insert, mem_singleton] at hn
    rcases hn with hn | rfl | rfl
    · exact htl n hn
    · exact hk2
    · omega
  have hns₁ : ∀ n ∈ C.lengths₁, 2 ≤ n := by
    intro n hn
    simp only [LiftedSeed.lengths₁, hk, mem_insert, mem_singleton] at hn
    omega
  have hrep : ∀ g, BoltzmannRep (Z g C.k) := fun g ↦ by
    have := boltzmannRep_scaled (J := J) (s := s) (twist g) C.k
    simpa only [← hZ] using this
  have hpos : 0 < Z 0 (2 * C.k) C.liftBeta := by
    rw [hZ]; exact gibbsTrace_pos (physicalTwisted_isHermitian _ _ _) _
  have hE' : ∀ β, Z 0 (4 * C.k) β = ∑ i, exp (-(β * En i)) := by rw [hk]; exact hE
  have htrial' : ∃ i, En i < -(κ * ((4 * C.k : ℕ) : ℝ)) := by rw [hk]; push_cast; exact htrial
  obtain ⟨h1, h2⟩ := purities_shift hC hκ0 κ (sectorApprox_scaled hs hb0 hZ _ hns₀)
    (sectorApprox_scaled hs hlb.le hZ _ hns₁) htab hrep En hE' htrial' hpos
  rw [hk, hZ, hZ, twist_zero, physicalTwistedZ_one J (by decide),
    physicalTwistedZ_one J (by decide)] at h1
  rw [hk, hZ, hZ, twist_zero, physicalTwistedZ_one J (by decide),
    physicalTwistedZ_one J (by decide)] at h2
  have hsp : 1 - ((c.sAt 0 : ℚ) : ℝ) ≤ (magic J).spatialPurity 32 (C.liftBeta * s) := by
    have : (C.spatialDefect : ℝ) ≤ (c.sAt 0 : ℚ) := by exact_mod_cast hs0
    rw [RPRing.spatialPurity]
    linarith
  have htp : 1 - ((c.tAt 0 : ℚ) : ℝ) ≤ (magic J).thermalPurity (2 * 32) (C.liftBeta * s) := by
    have : (C.thermalDefect : ℝ) ≤ (c.tAt 0 : ℚ) := by exact_mod_cast ht0
    rw [RPRing.thermalPurity, show 2 * ((C.liftBeta : ℝ) * s) = 2 * C.liftBeta * s by ring]
    linarith
  rw [physicalSpectrum_eq_magic J (by omega)]
  exact (magic J).gapGT_of_chainCertificate (n₀ := 32) (by norm_num) (by decide)
    (mul_pos hlb hs) hc ⟨rfl, rfl, rfl⟩ hsp htp hL hLe

/-! ### The trial input -/

/-- The trial input: a vector on `64` rungs with Rayleigh bounds `e_leg`, `e_rung` per rung for the
leg and rung parts of the untwisted ladder. -/
def TrialHolds (eLeg eRung : ℚ) : Prop :=
  ∃ ψ : (Fin 64 → Fin 2 × Fin 2) → ℂ, ψ ≠ 0 ∧
    (star ψ ⬝ᵥ (Hleg 1 64 *ᵥ ψ)).re ≤ 64 * eLeg * (star ψ ⬝ᵥ ψ).re ∧
    (star ψ ⬝ᵥ (Hrung 64 *ᵥ ψ)).re ≤ 64 * eRung * (star ψ ⬝ᵥ ψ).re

/-- The energy per rung of the trial vector in the family, `c₀ + x c₁`. -/
def RayInterval.c0 (iv : RayInterval) : ℚ := match iv.mode with | .J => iv.eLeg | .eps => iv.eRung
def RayInterval.c1 (iv : RayInterval) : ℚ := match iv.mode with | .J => iv.eRung | .eps => iv.eLeg

theorem affineFamily_rayleigh {n : Type*} [Fintype n] (A B : Matrix n n ℂ) (x : ℝ) (ψ : n → ℂ) :
    (star ψ ⬝ᵥ (affineFamily A B x *ᵥ ψ)).re =
      (star ψ ⬝ᵥ (A *ᵥ ψ)).re + x * (star ψ ⬝ᵥ (B *ᵥ ψ)).re := by
  simp only [affineFamily, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    Complex.add_re, Complex.re_ofReal_mul]

/-- The trial eigenvalue in the family at coupling `x ≥ 0`. -/
theorem trial_eigenvalue {iv : RayInterval} (htr : TrialHolds iv.eLeg iv.eRung) {x : ℝ}
    (hx : 0 ≤ x) :
    ∃ i, (family_isHermitian iv.mode 0 64 x).eigenvalues i ≤ 64 * (iv.c0 + x * iv.c1) := by
  obtain ⟨ψ, hψ, hl, hr⟩ := htr
  refine exists_eigenvalue_le _ hψ ?_
  have hn : 0 ≤ (star ψ ⬝ᵥ ψ).re := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    exact sum_nonneg fun i _ ↦ by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
  cases hm : iv.mode <;> simp only [family, twist_zero, affineFamily_rayleigh, RayInterval.c0,
    RayInterval.c1, hm] <;> push_cast <;> nlinarith

/-- An affine function negative at both ends of an interval is negative on it. -/
theorem affine_neg {x0 x1 x p q : ℝ} (h0 : p + q * x0 < 0) (h1 : p + q * x1 < 0) (hx0 : x0 ≤ x)
    (hx1 : x ≤ x1) : p + q * x < 0 := by
  rcases le_total 0 q with hq | hq <;> nlinarith

/-! ### The decidable check of an interval -/

/-- All rational conditions of an interval. -/
def RayInterval.OK (D : List GridEntry) (iv : RayInterval) : Prop :=
  TableOK D iv ∧ iv.seed.Valid ∧ iv.seed.kappa = 0 ∧ iv.seed.beta = iv.b ∧ iv.seed.k = 16 ∧
    iv.chain.Valid ∧ iv.seed.spatialDefect ≤ iv.chain.sAt 0 ∧
    iv.seed.thermalDefect ≤ iv.chain.tAt 0 ∧ 0 ≤ iv.x0 ∧
    iv.c0 + iv.x0 * iv.c1 + (iv.a0 + iv.a1 * iv.x0) < 0 ∧
    iv.c0 + iv.x1 * iv.c1 + (iv.a0 + iv.a1 * iv.x1) < 0 ∧
    |ceilD (iv.gap * iv.seed.liftBeta)| ≤ 8 ∧ expHi (iv.gap * iv.seed.liftBeta) ≤ iv.chain.r

instance (D : List GridEntry) (iv : RayInterval) : Decidable (iv.OK D) := by
  unfold RayInterval.OK; infer_instance

/-- The claimed gap is below `log r / β`. -/
theorem RayInterval.gap_le {D : List GridEntry} {iv : RayInterval} (h : iv.OK D) :
    (iv.gap : ℝ) ≤ log iv.chain.r / iv.seed.liftBeta := by
  obtain ⟨-, hV, -, -, -, -, -, -, -, -, -, h8, hr⟩ := h
  have hlb := liftBeta_pos hV
  rw [le_div_iff₀ hlb]
  have h1 := le_expHi h8
  have h2 : (expHi (iv.gap * iv.seed.liftBeta) : ℝ) ≤ iv.chain.r := by exact_mod_cast hr
  have hpos : (0 : ℝ) < iv.chain.r := (exp_pos _).trans_le (h1.trans h2)
  rw [← exp_le_exp, exp_log hpos]
  push_cast at h1
  linarith

/-- The common part of the two forms: purities and the gap at coupling `x` of the family. -/
theorem RayInterval.gap_family {D : List GridEntry} (hD : GridHolds D) {iv : RayInterval}
    (h : iv.OK D) (htr : TrialHolds iv.eLeg iv.eRung) {x J s : ℝ} (hs : 0 < s)
    (hx0 : (iv.x0 : ℝ) ≤ x) (hx1 : x ≤ iv.x1)
    (hZ : ∀ g n β, gibbsTrace (family iv.mode g n x) β = physicalTwistedZ J (twist g) n (β * s))
    {L : ℕ} (hL : 32 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum J L) (log iv.chain.r / (iv.seed.liftBeta * s)) := by
  obtain ⟨hT, hV, hκ, hβ, hk, hc, hs0, ht0, hx0pos, hl, hr, -, -⟩ := h
  have hxpos : 0 ≤ x := le_trans (by exact_mod_cast hx0pos) hx0
  have htab := tableOK_sound hD hT hx0 hx1
  have htab' : iv.seed.table.HoldsStrict (fun g n ↦ shiftedTrace iv.seed.beta (iv.a0 + iv.a1 * x) n
      (gibbsTrace (family iv.mode g n x) iv.seed.beta)) := by
    rw [hβ]; exact htab
  have hH := family_isHermitian iv.mode 0 64 x
  obtain ⟨i, hi⟩ := trial_eigenvalue htr hxpos
  have hneg : (iv.c0 + iv.a0 : ℝ) + (iv.c1 + iv.a1) * x < 0 := by
    have hl' : (iv.c0 + iv.a0 : ℝ) + (iv.c1 + iv.a1) * iv.x0 < 0 := by
      have : ((iv.c0 + iv.x0 * iv.c1 + (iv.a0 + iv.a1 * iv.x0) : ℚ) : ℝ) < 0 := by exact_mod_cast hl
      push_cast at this; linarith
    have hr' : (iv.c0 + iv.a0 : ℝ) + (iv.c1 + iv.a1) * iv.x1 < 0 := by
      have : ((iv.c0 + iv.x1 * iv.c1 + (iv.a0 + iv.a1 * iv.x1) : ℚ) : ℝ) < 0 := by exact_mod_cast hr
      push_cast at this; linarith
    exact affine_neg hl' hr' hx0 hx1
  refine gap_of_seed hs hV hκ hk (Z := fun g n β ↦ gibbsTrace (family iv.mode g n x) β) hZ
    (iv.a0 + iv.a1 * x) htab' hH.eigenvalues (fun β ↦ gibbsTrace_eq_sum hH β) ⟨i, ?_⟩ hc hs0 ht0
    hL hLe
  linarith

/-- **The `J` form on one interval.** -/
theorem RayInterval.gap_J {D : List GridEntry} (hD : GridHolds D) {iv : RayInterval}
    (hm : iv.mode = .J) (h : iv.OK D) (htr : TrialHolds iv.eLeg iv.eRung) {J : ℝ}
    (hx0 : (iv.x0 : ℝ) ≤ J) (hx1 : J ≤ iv.x1) {L : ℕ} (hL : 32 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum J L) iv.gap := by
  have := iv.gap_family hD h htr one_pos hx0 hx1 (J := J) (fun g n β ↦ by
    rw [hm, gibbsTrace_J, mul_one]) hL hLe
  rw [mul_one] at this
  exact this.mono (iv.gap_le h)

/-- **The `ε` form on one interval.** -/
theorem RayInterval.gap_eps {D : List GridEntry} (hD : GridHolds D) {iv : RayInterval}
    (hm : iv.mode = .eps) (h : iv.OK D) (htr : TrialHolds iv.eLeg iv.eRung) {ε : ℝ} (hε : 0 < ε)
    (hx0 : (iv.x0 : ℝ) ≤ ε) (hx1 : ε ≤ iv.x1) {L : ℕ} (hL : 32 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum (1 / ε) L) (iv.gap / ε) := by
  have := iv.gap_family hD h htr hε hx0 hx1 (J := 1 / ε) (fun g n β ↦ by
    rw [hm, gibbsTrace_eps hε.ne']) hL hLe
  refine this.mono ?_
  rw [← div_div]
  exact div_le_div_of_nonneg_right (iv.gap_le h) hε.le

end CertifiedGaps.HeisenbergLadder.Ray
