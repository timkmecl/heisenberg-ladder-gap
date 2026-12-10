/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import LadderRay.IntervalTable

/-!
# The seed on an interval: a real shift and an affine trial bound

* `purities_shift`: Lu's `LiftedSeed.purities` with the energy shift `κ` a real parameter (the seed data
  carry `kappa = 0`, and the traces are shifted by `κ`); on an interval, `κ = a(x)` depends on `x`.
* `exists_eigenvalue_le`: a nonzero vector with Rayleigh quotient `≤ c` gives an eigenvalue `≤ c`.
* `TrialHolds`: the trial input, Rayleigh bounds for `H_leg` and `H_rung` separately on `64` rungs;
  `TrialOK` checks the affine condition at both ends of the interval.
-/

open Real Finset Matrix

namespace CertifiedGaps.HeisenbergLadder.Ray

open CertifiedGaps CertifiedGaps.HeisenbergLadder.Magic

/-! ### The seed with a real shift -/

theorem shiftedTrace_ratio_spatial {β κ : ℝ} {k : ℕ} (z2 z4 : ℝ) :
    shiftedTrace β κ (4 * k) z4 / shiftedTrace β κ (2 * k) z2 ^ 2 = z4 / z2 ^ 2 := by
  rw [shiftedTrace_eq_pow, shiftedTrace_eq_pow]
  have hs : 0 < exp (-(β * κ)) := exp_pos _
  rw [mul_pow, ← pow_mul, show 2 * k * 2 = 4 * k by ring, mul_div_mul_left _ _ (by positivity)]

theorem shiftedTrace_ratio_thermal {β κ : ℝ} {n : ℕ} (z1 z2 : ℝ) :
    shiftedTrace (2 * β) κ n z2 / shiftedTrace β κ n z1 ^ 2 = z2 / z1 ^ 2 := by
  rw [shiftedTrace_eq_pow, shiftedTrace_eq_pow]
  have e : exp (-(2 * β * κ)) ^ n = (exp (-(β * κ)) ^ n) ^ 2 := by
    rw [← pow_mul, ← exp_nat_mul, ← exp_nat_mul]
    congr 1; push_cast; ring
  rw [e, mul_pow, mul_div_mul_left _ _ (by positivity)]

/-- **The lifted seed with a real shift.** As `LiftedSeed.purities`, for seed data with `kappa = 0`
and the table of the traces shifted by a real `κ`. -/
theorem purities_shift {C : LiftedSeed} (hC : C.Valid) (hκ0 : C.kappa = 0) (κ : ℝ)
    {Z : Fin 3 → ℕ → ℝ → ℝ}
    (happ₀ : SectorApprox SectorScheme.ion (fun g n ↦ Z g n C.beta) C.lengths₀)
    (happ : SectorApprox SectorScheme.ion (fun g n ↦ Z g n C.liftBeta) C.lengths₁)
    (htab : C.table.HoldsStrict (fun g n ↦ shiftedTrace C.beta κ n (Z g n C.beta)))
    (hrep : ∀ g, BoltzmannRep (Z g C.k)) {ι : Type*} [Fintype ι] (En : ι → ℝ)
    (hE : ∀ β, Z 0 (4 * C.k) β = ∑ i, exp (-(β * En i)))
    (htrial : ∃ i, En i < -(κ * ((4 * C.k : ℕ) : ℝ)))
    (hpos : 0 < Z 0 (2 * C.k) C.liftBeta) :
    1 - (C.spatialDefect : ℝ) ≤ Z 0 (4 * C.k) C.liftBeta / Z 0 (2 * C.k) C.liftBeta ^ 2 ∧
      1 - (C.thermalDefect : ℝ) ≤
        Z 0 (4 * C.k) (2 * C.liftBeta) / Z 0 (4 * C.k) C.liftBeta ^ 2 := by
  set Z' : Fin 3 → ℕ → ℝ → ℝ := fun g n β ↦ shiftedTrace β κ n (Z g n β)
  have hsc (β : ℝ) (ns : Finset ℕ) (h : SectorApprox SectorScheme.ion (fun g n ↦ Z g n β) ns) :
      SectorApprox SectorScheme.ion (fun g n ↦ Z' g n β) ns := by
    have := h.scale (exp_pos (-(β * κ)))
    simpa only [Z', shiftedTrace_eq_pow] using this
  have hz (n : ℕ) (z : ℝ) : shiftedTrace (C.beta : ℝ) (C.kappa : ℝ) n z = z := by
    rw [hκ0, shiftedTrace]; simp
  have htab' : C.table.HoldsStrict (fun g n ↦ shiftedTrace C.beta C.kappa n (Z' g n C.beta)) := by
    simpa only [hz] using htab
  have hrep' : ∀ g, BoltzmannRep (Z' g C.k) := fun g ↦ (hrep g).shift κ C.k
  have hE' : ∀ β, Z' 0 (4 * C.k) β = ∑ i, exp (-(β * (En i + κ * ((4 * C.k : ℕ) : ℝ)))) := by
    intro β
    simp only [Z']
    rw [hE, BoltzmannRep.shiftedTrace_eq]
  have htrial' : ∃ i, En i + κ * ((4 * C.k : ℕ) : ℝ) < -((C.kappa : ℝ) * ((4 * C.k : ℕ) : ℝ)) := by
    obtain ⟨i, hi⟩ := htrial
    exact ⟨i, by rw [hκ0]; push_cast at hi ⊢; linarith⟩
  have hpos' : 0 < Z' 0 (2 * C.k) C.liftBeta := by
    simp only [Z', shiftedTrace]; exact mul_pos (exp_pos _) hpos
  obtain ⟨h1, h2⟩ := C.purities hC (hsc _ _ happ₀) (hsc _ _ happ) htab' hrep' _ hE' htrial' hpos'
  simp only [Z'] at h1 h2
  rw [shiftedTrace_ratio_spatial] at h1
  rw [shiftedTrace_ratio_thermal] at h2
  exact ⟨h1, h2⟩

/-! ### Rayleigh quotients -/

/-- A nonzero vector with `Re ⟨ψ, H ψ⟩ ≤ c ‖ψ‖²` gives an eigenvalue `≤ c`. -/
theorem exists_eigenvalue_le {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) {ψ : n → ℂ} (hψ : ψ ≠ 0) {c : ℝ}
    (h : (star ψ ⬝ᵥ (H *ᵥ ψ)).re ≤ c * (star ψ ⬝ᵥ ψ).re) : ∃ i, hH.eigenvalues i ≤ c := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hψ
  set V : Matrix n n ℂ := Matrix.of fun i _ ↦ ψ i
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  set W := star U * V
  have hU : U * star U = 1 := by simp [U]
  have e1 : (star ψ ⬝ᵥ (H *ᵥ ψ)).re = ∑ k, hH.eigenvalues k * Complex.normSq (W k a) := by
    rw [← conj_diag_re hH V a]
    congr 1
    simp only [V, mul_apply, dotProduct, mulVec, star_apply, of_apply, Pi.star_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    ring
  have e2 : (star ψ ⬝ᵥ ψ).re = ∑ k, Complex.normSq (W k a) := by
    have : star W * W = star V * V := by
      simp only [W, star_mul, star_star, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U, hU, Matrix.one_mul]
    have h2 : ((star W * W) a a).re = ∑ k, Complex.normSq (W k a) := by
      rw [mul_apply, Complex.re_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    rw [← h2, this]
    simp [V, mul_apply, dotProduct]
  have hpos : 0 < ∑ k, Complex.normSq (W k a) := by
    rw [← e2]
    have : 0 < Complex.normSq (ψ a) := Complex.normSq_pos.2 ha
    have hsum : (star ψ ⬝ᵥ ψ).re = ∑ i, Complex.normSq (ψ i) := by
      simp [dotProduct, Complex.re_sum, Complex.mul_re]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Complex.normSq_apply]
    rw [hsum]
    exact lt_of_lt_of_le this (single_le_sum (fun i _ ↦ Complex.normSq_nonneg (ψ i)) (mem_univ a))
  by_contra hne
  push Not at hne
  have : c * ∑ k, Complex.normSq (W k a) < ∑ k, hH.eigenvalues k * Complex.normSq (W k a) := by
    rw [mul_sum]
    obtain ⟨k₀, hk₀⟩ : ∃ k, 0 < Complex.normSq (W k a) := by
      by_contra h0; push Not at h0
      exact (lt_irrefl _ (hpos.trans_le (sum_nonpos fun k _ ↦ h0 k)))
    exact sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_right (hne k).le (Complex.normSq_nonneg _))
      ⟨k₀, mem_univ _, mul_lt_mul_of_pos_right (hne k₀) hk₀⟩
  rw [← e1, ← e2] at this
  linarith

end CertifiedGaps.HeisenbergLadder.Ray
