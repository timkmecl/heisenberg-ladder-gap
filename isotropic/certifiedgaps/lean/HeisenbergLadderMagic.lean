/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import CertifiedGaps.Models.HeisenbergLadderPhysical

/-!
# The two-leg ladder in the magic basis

In the magic basis of a rung,

  `e₁ = (|↑↑⟩ + |↓↓⟩)/√2`, `e₂ = i(|↑↑⟩ - |↓↓⟩)/√2`, `e₃ = -i(|↑↓⟩ + |↓↑⟩)/√2`,
  `e₄ = (|↑↓⟩ - |↓↑⟩)/√2`,

every leg spin matrix is `i` times a real antisymmetric matrix, `V† S_{a,α} V = i X_{a,α}`, and the
rung exchange is `diag(1/4, 1/4, 1/4, -3/4)`. So a leg bond is `S ⊗ S = -X ⊗ X` and the physical
ladder is unitarily equivalent to the reflection-positive ring `magic J⊥` with real
antisymmetric bond factors `X_{a,α}`, on-site term `J⊥ diag(1/4, 1/4, 1/4, -3/4)` and no internal
reflection. (The sign of `e₃` makes the cyclic relabeling of the axes a plain permutation of
the basis.) This is the form the single-site sector theorems (`Transfer/SingleSiteD2.lean`,
`Transfer/SingleSiteA4.lean`) need; in it the spin rotations act by real signed permutations.

The rung index `Fin 2 × Fin 2` is read as `Fin 4` through `finProdFinEquiv`: the physical basis
`↑↑, ↑↓, ↓↑, ↓↓` and the magic basis `e₁, …, e₄`. To keep `√2` out of the entrywise proofs,
`V = W/√2` with `W` the matrix of the vectors `√2 eₖ` (entries `0, ±1, ±i`).

## Main results

* `magic`: the ladder in the magic basis as an `RPRing`.
* `physicalHamiltonian_eq_magic`: `H_L = V^{⊗L} H_L^{magic} V^{†⊗L}` for `L ≠ 1`.
* `physicalSpectrum_eq_magic`: the physical and magic ladders have the same spectrum.
-/

open Matrix
open scoped Kronecker

namespace CertifiedGaps.HeisenbergLadder.Magic

open SpinHalf

/-- A `4 × 4` matrix as a matrix on the rung space `Fin 2 × Fin 2`. -/
def rung {R : Type*} (A : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
  A.submatrix finProdFinEquiv finProdFinEquiv

/-- Twice the real antisymmetric generators `X_{a,α}`: leg `a` (rows), axis `α` (columns). -/
def X2tab : Fin 2 → Fin 3 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![!![0, 0, -1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, -1, 0, 0],
      !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0],
      !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]],
    ![!![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0],
      !![0, 0, 0, -1; 0, 0, 1, 0; 0, -1, 0, 0; 1, 0, 0, 0],
      !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]]]

/-- Twice the generator `X_{a,α}`. -/
def X2 (α : Fin 2 × Fin 3) : Matrix (Fin 4) (Fin 4) ℤ := X2tab α.1 α.2

/-- The integer generators are antisymmetric (checked by `decide`). -/
theorem X2_antisymm : ∀ α i j, X2 α j i = -X2 α i j := by decide

/-- The real bond factors `X_{a,α} = X2_{a,α}/2`. -/
noncomputable def X (α : Fin 2 × Fin 3) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  rung ((X2 α).map fun z ↦ (z : ℝ) / 2)

/-- Four times the rung exchange in the magic basis, `diag(1, 1, 1, -3)`. -/
def O4 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.diagonal ![1, 1, 1, -3]

/-- The rung exchange `S_a · S_b` in the magic basis. -/
noncomputable def rungO : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := rung (O4.map fun z ↦ (z : ℝ) / 4)

/-- The vectors `√2 eₖ` as columns, in the physical basis `↑↑, ↑↓, ↓↑, ↓↓`. -/
def W4 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, Complex.I, 0, 0; 0, 0, -Complex.I, 1; 0, 0, -Complex.I, -1; 1, -Complex.I, 0, 0]

/-- `√2 V`. -/
def W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := rung W4

/-- The change of basis to the magic basis, `V = W/√2`. -/
noncomputable def V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ((Real.sqrt 2 : ℂ))⁻¹ • W

/-- `(1/√2)·conj(1/√2) = 1/2`. -/
theorem inv_sqrt_two_mul_star : ((Real.sqrt 2 : ℂ))⁻¹ * star ((Real.sqrt 2 : ℂ))⁻¹ = 1 / 2 := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Conjugation by `V` is half the conjugation by `W`. -/
theorem V_conj (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    V * A * Vᴴ = (1 / 2 : ℂ) • (W * A * Wᴴ) := by
  rw [V, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_sqrt_two_mul_star]

/-- Conjugation by `V†` is half the conjugation by `W†`. -/
theorem V_conj' (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Vᴴ * A * V = (1 / 2 : ℂ) • (Wᴴ * A * W) := by
  rw [V, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    inv_sqrt_two_mul_star]

/-- `W W† = 2`. -/
theorem W_mul_conjTranspose : W * Wᴴ = (2 : ℂ) • 1 := by
  ext ⟨a, b⟩ ⟨c, e⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
    simp [W, W4, rung, mul_apply, conjTranspose_apply, Fintype.sum_prod_type, finProdFinEquiv,
      Fin.sum_univ_two, one_apply] <;> norm_num

/-- `W† W = 2`. -/
theorem conjTranspose_mul_W : Wᴴ * W = (2 : ℂ) • 1 := by
  ext ⟨a, b⟩ ⟨c, e⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
    simp [W, W4, rung, mul_apply, conjTranspose_apply, Fintype.sum_prod_type, finProdFinEquiv,
      Fin.sum_univ_two, one_apply] <;> norm_num

/-- `V` is unitary. -/
theorem V_mul_conjTranspose : V * Vᴴ = 1 := by
  have h := V_conj 1
  simp only [Matrix.mul_one] at h
  rw [W_mul_conjTranspose, smul_smul] at h
  rw [h]; norm_num

/-- `V` is unitary. -/
theorem conjTranspose_mul_V : Vᴴ * V = 1 := by
  have h := V_conj' 1
  simp only [Matrix.mul_one] at h
  rw [conjTranspose_mul_W, smul_smul] at h
  rw [h]; norm_num

/-- The bond factors are antisymmetric. -/
theorem X_antisymm (α : Fin 2 × Fin 3) : (X α)ᵀ = -X α := by
  ext p q
  simp only [X, rung, transpose_apply, submatrix_apply, map_apply, Matrix.neg_apply]
  rw [X2_antisymm α]
  push_cast
  ring

/-- The rung term is symmetric. -/
theorem rungO_symm : rungOᵀ = rungO := by
  ext ⟨p, q⟩ ⟨r, s⟩
  fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;>
    simp [rungO, O4, rung, finProdFinEquiv]

/-- **The ladder in the magic basis**: bond factors `X_{a,α}`, on-site term `J⊥ S_a · S_b`
(`= J⊥ diag(1/4, 1/4, 1/4, -3/4)`), no internal reflection. -/
noncomputable def magic (Jperp : ℝ) : RPRing (Fin 2 × Fin 2) (Fin 2 × Fin 3) where
  C := X
  o := Jperp • rungO
  C_symm α := .inr (X_antisymm α)
  o_symm := by rw [transpose_smul, rungO_symm]

set_option maxHeartbeats 4000000 in
-- 6 identities of 16 complex entries, each a sum of 16 products: entrywise `simp` is slow.
/-- The leg spin matrices in the magic basis: `V X_{a,α} V† = -i S_{a,α}`. -/
theorem V_X_V (α : Fin 2 × Fin 3) :
    V * (X α).map (↑) * Vᴴ = (-Complex.I) • legS α := by
  rw [V_conj]
  obtain ⟨a, k⟩ := α
  ext ⟨p, q⟩ ⟨r, s⟩
  fin_cases a <;> fin_cases k <;> fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;>
    simp [X, X2, X2tab, W, W4, rung, legS, spinHalf, mul_apply, conjTranspose_apply,
      Fintype.sum_prod_type, finProdFinEquiv, Fin.sum_univ_two, one_apply] <;>
    ring_nf <;> simp [Complex.ext_iff] <;> norm_num

set_option maxHeartbeats 4000000 in
-- 16 complex entries, each a sum of 16 products: entrywise `simp` is slow.
/-- The rung exchange in the magic basis: `V rungO V† = ∑_α S_α ⊗ S_α`. -/
theorem V_rungO_V : V * rungO.map (↑) * Vᴴ = ∑ k, spinHalf k ⊗ₖ spinHalf k := by
  rw [V_conj]
  ext ⟨p, q⟩ ⟨r, s⟩
  fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;>
    simp [rungO, O4, W, W4, rung, spinHalf, mul_apply, conjTranspose_apply, Matrix.sum_apply,
      Fintype.sum_prod_type, finProdFinEquiv, Fin.sum_univ_two, Fin.sum_univ_three,
      diagonal_apply] <;>
    ring_nf <;> simp [Complex.ext_iff] <;> norm_num

/-- **The physical ladder is the magic ladder in another basis**: for `L ≠ 1`,
`H_L = V^{⊗L} H_L^{magic} V^{†⊗L}`. -/
theorem physicalHamiltonian_eq_magic (Jperp : ℝ) {L : ℕ} (hL : L ≠ 1) :
    physicalHamiltonian Jperp L =
      piTensor (fun _ : Fin L ↦ V) * (magic Jperp).hamiltonian L *
        piTensor (fun _ : Fin L ↦ Vᴴ) := by
  rw [(magic Jperp).conj_hamiltonian (fun _ ↦ V) (fun _ ↦ V_mul_conjTranspose) hL,
    physicalHamiltonian]
  have hD : ∀ α, (magic Jperp).Dc α = (magic Jperp).Cc α :=
    (magic Jperp).Dc_eq_of_refl rfl
  have hC : ∀ α, V * (magic Jperp).Cc α * Vᴴ = (-Complex.I) • legS α := fun α ↦ V_X_V α
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    rw [hD, hC]
    congr 1
    rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, neg_mul_neg,
      Complex.I_mul_I, neg_one_smul, neg_neg]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have : (magic Jperp).oc = (Jperp : ℂ) • rungO.map (↑) := by
      ext i k; simp [RPRing.oc, magic]
    rw [this, Matrix.mul_smul, Matrix.smul_mul, V_rungO_V]

/-- **The physical and magic ladders have the same spectrum** with multiplicity (`L ≠ 1`). -/
theorem physicalSpectrum_eq_magic (Jperp : ℝ) {L : ℕ} (hL : L ≠ 1) :
    physicalSpectrum Jperp L = (magic Jperp).spectrum L :=
  (magic Jperp).eigenvalues_eq_spectrum (fun _ ↦ V) (fun _ ↦ V_mul_conjTranspose)
    (physicalHamiltonian_isHermitian Jperp L) (physicalHamiltonian_eq_magic Jperp hL)

end CertifiedGaps.HeisenbergLadder.Magic
