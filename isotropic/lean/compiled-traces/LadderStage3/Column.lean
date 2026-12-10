/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import LadderStage3.Energy
import CertifiedGaps.Trace.HornerEisenstein
import CertifiedGaps.Trace.Poisson
import CertifiedGaps.Trace.Frobenius

/-!
# The integer columns and their error

With `B = α I - 8 H_n(g)` over `ℤ[ω]` (`thermalMatrix`, `α = 128 - ⌈12.93 n⌉`) and `W = B / 128`,
the energy bounds make `W` a contraction for `2 ≤ n ≤ 8` (`thermalMatrix_contraction`), and

  `e^{-(11/2)(H + c)} = e^{88 (W - 1)}`,  `c = 16 - α/8`   (`gibbsHalf_thermal`).

The column `z_ρ ← ⌊B z / 128⌋ + q_j e_ρ` (`j = 240, …, 0`, `q_j = ⌊2⁹² p_j⌋` with the Poisson
weights of mean `88` conditioned to `j ≤ 240`) is within `241 (2 · 256 + 1) + 1` of
`2⁹² e^{-(11/2)(H + c)} e_ρ` (`thermalColumn_error`).
-/

open Matrix Finset
open scoped Nat

namespace CertifiedGaps.HeisenbergLadder.Stage3

open CertifiedGaps.Trace CertifiedGaps.Trace.EisensteinInt CertifiedGaps.Spectral

theorem qform_ofReal_smul' {m : Type*} [Fintype m] (r : ℝ) (A : Matrix m m ℂ) (x : m → ℂ) :
    qform ((r : ℂ) • A) x = r * qform A x :=
  qform_smul_left r A x

/-- The diagonal shift `α = 128 - ⌈12.93 n⌉`. -/
def thermalDiag (n : ℕ) : ℤ := 128 - (1293 * n + 99) / 100

/-- The matrix `B = α I - 8 H_n(g)` over `ℤ[ω]`. -/
def thermalMatrix (n : ℕ) (g : Fin 3) : Matrix (Fin n → Rung) (Fin n → Rung) EisensteinInt :=
  (thermalDiag n : EisensteinInt) • (1 : Matrix (Fin n → Rung) (Fin n → Rung) _) - ringE n g

/-- The scale `Q = 2⁹²`. -/
def thermalScale : ℚ := 2 ^ 92

/-- The coefficients `q_j = ⌊2⁹² p_j⌋`, `p_j` the Poisson weights of mean `88` conditioned to
`j ≤ 240`. -/
def thermalCoeff (j : ℕ) : ℤ := ⌊thermalScale * poissonWeight 88 240 j⌋

/-- The column `z_ρ` of the integer recursion. -/
def thermalColumn (n : ℕ) (g : Fin 3) (ρ : Fin n → Rung) : (Fin n → Rung) → EisensteinInt :=
  hornerFloorE (thermalMatrix n g) 128 thermalCoeff ρ 240

/-- The twisted ladder `H_n(g)`. -/
noncomputable def hamC (n : ℕ) (g : Fin 3) : Matrix (Fin n → Rung) (Fin n → Rung) ℂ :=
  Magic.physicalTwisted 1 (twistRot g) n

theorem hamC_isHermitian (n : ℕ) (g : Fin 3) : (hamC n g).IsHermitian :=
  Magic.physicalTwisted_isHermitian 1 _ n

/-- The shift `c = 16 - α/8` of the half step. -/
noncomputable def thermalShift (n : ℕ) : ℝ := 16 - (thermalDiag n : ℝ) / 8

/-- The complex matrix `W = B / 128`. -/
noncomputable def thermalR (n : ℕ) (g : Fin 3) : Matrix (Fin n → Rung) (Fin n → Rung) ℂ :=
  ((128 : ℕ) : ℂ)⁻¹ • (thermalMatrix n g).map toComplex

theorem thermalMatrix_map (n : ℕ) (g : Fin 3) :
    (thermalMatrix n g).map toComplex =
      ((thermalDiag n : ℝ) : ℂ) • (1 : Matrix (Fin n → Rung) (Fin n → Rung) ℂ) - ringC n g := by
  ext σ τ
  simp only [thermalMatrix, ringC, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, map_sub, smul_eq_mul]
  split_ifs <;> simp

/-- `W = 1 - (H + c) / 16`. -/
theorem thermalR_eq {n : ℕ} (hn : 2 ≤ n) (g : Fin 3) :
    thermalR n g = 1 - ((1 / 16 : ℝ) : ℂ) • (hamC n g + ((thermalShift n : ℝ) : ℂ) • 1) := by
  rw [thermalR, thermalMatrix_map, ringC, ringE_map hn, hamC, thermalShift]
  push_cast
  module

theorem thermalR_isHermitian {n : ℕ} (hn : 2 ≤ n) (g : Fin 3) : (thermalR n g).IsHermitian := by
  rw [thermalR_eq hn]
  exact isHermitian_one.sub (((hamC_isHermitian n g).add
    (isHermitian_one.smul (Complex.conj_ofReal _))).smul (Complex.conj_ofReal _))

/-- `α + 12.93 n ≤ 128` and `α - 16.93 n ≥ -128` for `n ≤ 8`. -/
theorem thermalDiag_bounds {n : ℕ} (h8 : n ≤ 8) :
    (thermalDiag n : ℝ) + 1293 / 100 * n ≤ 128 ∧ -128 ≤ (thermalDiag n : ℝ) - 1693 / 100 * n := by
  have h1 : 100 * thermalDiag n + 1293 * n ≤ 12800 := by
    rw [thermalDiag]; omega
  have h2 : -12800 ≤ 100 * thermalDiag n - 1693 * n := by
    rw [thermalDiag]; omega
  constructor
  · have : ((100 * thermalDiag n + 1293 * n : ℤ) : ℝ) ≤ 12800 := by exact_mod_cast h1
    push_cast at this; linarith
  · have : (-12800 : ℝ) ≤ ((100 * thermalDiag n - 1693 * n : ℤ) : ℝ) := by exact_mod_cast h2
    push_cast at this; linarith

/-- **`W` is a contraction** for `2 ≤ n ≤ 8`. -/
theorem abs_qform_thermalR_le {n : ℕ} (hn : 2 ≤ n) (h8 : n ≤ 8) (g : Fin 3)
    (x : (Fin n → Rung) → ℂ) : |qform (thermalR n g) x| ≤ nsq x := by
  obtain ⟨hlo, hhi⟩ := ringC_bounds hn g x
  obtain ⟨d1, d2⟩ := thermalDiag_bounds h8
  have hq : qform (thermalR n g) x = 1 / 128 * ((thermalDiag n : ℝ) * nsq x - qform (ringC n g) x) := by
    rw [thermalR, thermalMatrix_map,
      show ((128 : ℕ) : ℂ)⁻¹ = (((1 / 128 : ℝ)) : ℂ) by push_cast; ring,
      qform_ofReal_smul', qform_sub_left, qform_ofReal_smul', qform_one]
  have hx := nsq_nonneg x
  rw [hq, abs_le]
  constructor <;> nlinarith

/-- `B = 128 W` is a scaled contraction, the hypothesis of the Horner error bound. -/
theorem thermalMatrix_contraction {n : ℕ} (hn : 2 ≤ n) (h8 : n ≤ 8) (g : Fin 3) :
    IsScaledContractionE (thermalMatrix n g) 128 := by
  intro v
  have hR := thermalR_isHermitian hn g
  have hD : (thermalMatrix n g).map toComplex = ((128 : ℕ) : ℂ) • thermalR n g := by
    rw [thermalR, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]
  have hRv : nsq (thermalR n g *ᵥ v) ≤ 1 ^ 2 * nsq v := by
    conv_lhs => rw [← Spectral.hermFun_id hR]
    exact Spectral.nsq_hermFun_mulVec_le hR id
      (Spectral.abs_eigenvalues_le_one_of_qform hR (abs_qform_thermalR_le hn h8 g)) v
  rw [hD, Matrix.smul_mulVec, nsq_smul]
  have h128 : ‖((128 : ℕ) : ℂ)‖ = (128 : ℕ) := by simp
  rw [h128]
  nlinarith [nsq_nonneg (thermalR n g *ᵥ v)]

/-- **The half step is the Poisson exponential**: `e^{-(11/2)(H + c)} = e^{88 (W - 1)}`. -/
theorem gibbsHalf_thermal {n : ℕ} (hn : 2 ≤ n) (g : Fin 3) :
    gibbsHalf (hamC n g) 11 (thermalShift n) =
      NormedSpace.exp ((88 : ℂ) • (thermalR n g - 1)) := by
  rw [gibbsHalf, thermalR_eq hn]
  congr 1
  push_cast
  module

/-! ### The column error -/

/-- The Poisson truncation at `(88, 240)`: `η < 2⁻¹⁰⁰`. -/
theorem poissonError_88_240 : poissonError 88 240 < 1 / 2 ^ 100 := by
  have h := poissonError_le_three_pow_div 88 240
  simp only [Nat.cast_ofNat] at h
  refine h.trans_lt ?_
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  norm_num

/-- The column error `241 (2 · 256 + 1) + 1`. -/
def columnError : ℕ := 123634

/-- The Frobenius error `ℰ = 256 E ≥ √(4ⁿ) E`. -/
def frobeniusError : ℕ := 256 * columnError

theorem card_states (n : ℕ) : Fintype.card (Fin n → Rung) = 4 ^ n := by
  simp [Fintype.card_prod]

theorem card_states_le {n : ℕ} (h8 : n ≤ 8) :
    ((Fintype.card (Fin n → Rung) : ℕ) : ℝ) ≤ 256 ^ 2 := by
  rw [card_states]
  have : 4 ^ n ≤ 4 ^ 8 := Nat.pow_le_pow_right (by norm_num) h8
  exact_mod_cast this.trans (by norm_num)

/-- **The column error**: `‖z_ρ - Q e^{-(11/2)(H + c)} e_ρ‖ ≤ 123634`. -/
theorem thermalColumn_error {n : ℕ} (hn : 2 ≤ n) (h8 : n ≤ 8) (g : Fin 3) (ρ : Fin n → Rung) :
    nsq ((fun w ↦ toComplex (thermalColumn n g ρ w)) - ((thermalScale : ℝ) : ℂ) •
      (gibbsHalf (hamC n g) 11 (thermalShift n) *ᵥ Pi.single ρ 1)) ≤
      (columnError : ℝ) ^ 2 := by
  set R := thermalR n g with hRdef
  have hR := thermalR_isHermitian hn g
  have hspec := Spectral.abs_eigenvalues_le_one_of_qform hR (abs_qform_thermalR_le hn h8 g)
  set e : (Fin n → Rung) → ℂ := Pi.single ρ 1
  set P := ∑ j ∈ range 241, (poissonWeight 88 240 j : ℂ) • R ^ j with hP
  set Q : ℝ := (thermalScale : ℝ) with hQ
  have hδ : Real.sqrt (Fintype.card (Fin n → Rung)) ≤ 256 := by
    rw [Real.sqrt_le_left (by norm_num)]
    exact card_states_le h8
  have hH := hornerFloorE_error_nsq (by norm_num) (thermalMatrix_contraction hn h8 g)
    hδ ρ (q := thermalCoeff)
    (a := fun j ↦ ((thermalScale * poissonWeight 88 240 j : ℚ) : ℝ)) 240
    (fun j _ ↦ by rw [thermalCoeff, ← Rat.floor_cast (α := ℝ)]; exact abs_floor_sub_le_one _)
  have hpoly : (∑ j ∈ range (240 + 1),
      (((thermalScale * poissonWeight 88 240 j : ℚ) : ℝ) : ℂ) •
        (((128 : ℕ) : ℂ)⁻¹ • (thermalMatrix n g).map toComplex) ^ j) = (Q : ℂ) • P := by
    rw [hP, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, hQ, hRdef, thermalR]
    push_cast
    rfl
  rw [hpoly] at hH
  have hF := nsq_exp_sub_poisson_mulVec_le hR hspec (m := 88) (by norm_num) 240 e
  have hF' : poissonError ((88 : ℚ) : ℝ) 240 ^ 2 ≤ (1 / 2 ^ 100) ^ 2 := by
    have := poissonError_88_240
    have h0 := poissonError_nonneg (m := ((88 : ℚ) : ℝ)) (by norm_num) 240
    push_cast at h0 ⊢
    exact pow_le_pow_left₀ h0 this.le 2
  have he1 : nsq e = 1 := by
    rw [nsq_eq_sum, Finset.sum_eq_single ρ (fun b _ hb ↦ by simp [e, hb]) (by simp)]
    simp [e]
  rw [he1, mul_one] at hF
  have hF2 := hF.trans hF'
  push_cast at hF2
  rw [gibbsHalf_thermal hn]
  have hsplit : (fun w ↦ toComplex (thermalColumn n g ρ w)) -
      (Q : ℂ) • (NormedSpace.exp ((88 : ℂ) • (R - 1)) *ᵥ e) =
      (fun i ↦ toComplex (thermalColumn n g ρ i) - (((Q : ℂ) • P) *ᵥ e) i) +
        (-(Q : ℂ)) • ((NormedSpace.exp ((88 : ℂ) • (R - 1)) - P) *ᵥ e) := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_mulVec,
      Matrix.sub_mulVec]
    ring
  have hQ0 : 0 ≤ Q := by rw [hQ, thermalScale]; positivity
  have hQ2 : nsq ((-(Q : ℂ)) • ((NormedSpace.exp ((88 : ℂ) • (R - 1)) - P) *ᵥ e)) ≤
      (Q * (1 / 2 ^ 100)) ^ 2 := by
    rw [nsq_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hQ0, mul_pow]
    exact mul_le_mul_of_nonneg_left hF2 (by positivity)
  have hH' : nsq (fun i ↦ toComplex (thermalColumn n g ρ i) - (((Q : ℂ) • P) *ᵥ e) i) ≤
      ((240 + 1) * (2 * 256 + 1) : ℝ) ^ 2 := by
    have h241 : ((240 : ℕ) : ℝ) + 1 = 240 + 1 := by norm_num
    rw [h241] at hH
    exact hH
  rw [hsplit]
  refine (nsq_add_le_sq (a := (240 + 1) * (2 * 256 + 1)) (b := Q * (1 / 2 ^ 100))
    (by positivity) (by positivity) hH' hQ2).trans ?_
  have hQv : Q * (1 / 2 ^ 100) ≤ 1 := by rw [hQ, thermalScale]; norm_num
  rw [columnError]
  push_cast
  gcongr
  linarith

end CertifiedGaps.HeisenbergLadder.Stage3
