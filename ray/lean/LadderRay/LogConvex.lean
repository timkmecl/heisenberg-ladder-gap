/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import CertifiedGaps.Ring.Hamiltonian

/-!
# Log-convexity of partition functions in a coupling

**Theorem** (`convexOn_logGibbsTrace`). For Hermitian `A, B` and real `β`, the function
`x ↦ log Tr e^{-β (A + x B)}` is convex on `ℝ`.

The proof is the one of the paper (Lemma *log-convexity*), arranged so that no entropy is needed:

* `peierls`: for every unitary `V`, `∑ᵢ exp(-β Re (V* H V)ᵢᵢ) ≤ Tr e^{-βH}` (Jensen for `exp` in the
  eigenbasis of `H`; the weights `|(U* V)ₖᵢ|²` are doubly stochastic);
* with `V` the eigenbasis of `H(x)`, `x = a x₀ + b x₁`, the diagonal entries are affine in `x`, so
  `Tr e^{-β H(x)} = ∑ᵢ exp(a cᵢ + b dᵢ)`; the scalar log-sum-exp inequality and `peierls` at `x₀`, `x₁`
  finish the proof.

The two unitary-matrix lemmas follow `exp_quad_le_sum_sq_exp` and `sum_orthonormal_overlap_sq` of
D. Richards-Smith's `haldane-purity-lean` (MIT), rewritten for complex Hermitian matrices.
-/

open Matrix Finset Real

namespace CertifiedGaps.HeisenbergLadder.Ray

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For a unitary `W`, the squared moduli of each column sum to one. -/
theorem sum_normSq_col {W : Matrix n n ℂ} (hW : Wᴴ * W = 1) (i : n) :
    ∑ k, Complex.normSq (W k i) = 1 := by
  have h := congrFun (congrFun hW i) i
  rw [mul_apply, one_apply_eq] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one, ← h]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [conjTranspose_apply, Complex.normSq_eq_conj_mul_self]
  rfl

/-- For a unitary `W`, the squared moduli of each row sum to one. -/
theorem sum_normSq_row {W : Matrix n n ℂ} (hW : W * Wᴴ = 1) (k : n) :
    ∑ i, Complex.normSq (W k i) = 1 := by
  have h := congrFun (congrFun hW k) k
  rw [mul_apply, one_apply_eq] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one, ← h]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [conjTranspose_apply, Complex.normSq_eq_conj_mul_self, mul_comm]
  rfl

/-- The diagonal of a conjugate of a Hermitian matrix in terms of its eigenvalues:
`Re (V* H V)ᵢᵢ = ∑ₖ λₖ |(U* V)ₖᵢ|²`, `U` the eigenvector matrix of `H`. -/
theorem conj_diag_re {H : Matrix n n ℂ} (hH : H.IsHermitian) (V : Matrix n n ℂ) (i : n) :
    ((star V * H * V) i i).re = ∑ k, hH.eigenvalues k *
      Complex.normSq ((star (hH.eigenvectorUnitary : Matrix n n ℂ) * V) k i) := by
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hH' : H = U * diagonal (fun k ↦ (hH.eigenvalues k : ℂ)) * star U := by
    conv_lhs => rw [hH.spectral_theorem]
    rfl
  set μ := hH.eigenvalues
  clear_value μ U
  set W := star U * V
  have e : star V * H * V = star W * diagonal (fun k ↦ (μ k : ℂ)) * W := by
    rw [hH']
    simp only [W, star_mul, star_star, Matrix.mul_assoc]
  rw [e, mul_apply, Complex.re_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [mul_diagonal, star_apply]
  have : star (W k i) * (μ k : ℂ) * W k i = ((μ k * Complex.normSq (W k i) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, Complex.star_def]
    ring
  rw [this, Complex.ofReal_re]

/-- **Peierls' inequality.** For a Hermitian `H`, a unitary `V` and real `β`,
`∑ᵢ exp(-β Re (V* H V)ᵢᵢ) ≤ Tr e^{-βH}`. -/
theorem peierls {H : Matrix n n ℂ} (hH : H.IsHermitian) (V : unitary (Matrix n n ℂ)) (β : ℝ) :
    ∑ i, exp (-(β * ((star (V : Matrix n n ℂ) * H * V) i i).re)) ≤ gibbsTrace H β := by
  set U : unitary (Matrix n n ℂ) := hH.eigenvectorUnitary
  set W : Matrix n n ℂ := star (U : Matrix n n ℂ) * V
  have hU1 : (U : Matrix n n ℂ) * star (U : Matrix n n ℂ) = 1 := by
    simp
  have hU2 : star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 := by
    simp
  have hV1 : (V : Matrix n n ℂ) * star (V : Matrix n n ℂ) = 1 := by
    simp
  have hV2 : star (V : Matrix n n ℂ) * (V : Matrix n n ℂ) = 1 := by
    simp
  have hW1 : Wᴴ * W = 1 := by
    simp only [W, ← star_eq_conjTranspose, star_mul, star_star]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U : Matrix n n ℂ), hU1, Matrix.one_mul, hV2]
  have hW2 : W * Wᴴ = 1 := by
    simp only [W, ← star_eq_conjTranspose, star_mul, star_star]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (V : Matrix n n ℂ), hV1, Matrix.one_mul, hU2]
  rw [gibbsTrace_eq_sum hH]
  calc ∑ i, exp (-(β * ((star (V : Matrix n n ℂ) * H * V) i i).re))
      = ∑ i, exp (∑ k, Complex.normSq (W k i) * (-(β * hH.eigenvalues k))) := by
        refine sum_congr rfl fun i _ ↦ ?_
        rw [conj_diag_re hH, mul_sum, ← sum_neg_distrib]
        congr 1
        refine sum_congr rfl fun k _ ↦ ?_
        ring
    _ ≤ ∑ i, ∑ k, Complex.normSq (W k i) * exp (-(β * hH.eigenvalues k)) := by
        refine sum_le_sum fun i _ ↦ ?_
        have := convexOn_exp.map_sum_le (t := univ) (w := fun k ↦ Complex.normSq (W k i))
          (p := fun k ↦ -(β * hH.eigenvalues k)) (fun k _ ↦ Complex.normSq_nonneg _)
          (sum_normSq_col hW1 i) (fun _ _ ↦ Set.mem_univ _)
        simpa only [smul_eq_mul] using this
    _ = ∑ k, exp (-(β * hH.eigenvalues k)) := by
        rw [sum_comm]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [← sum_mul, sum_normSq_row hW2 k, one_mul]

/-- In its own eigenbasis, the diagonal of a Hermitian matrix is its eigenvalue list. -/
theorem eigen_diag_re {H : Matrix n n ℂ} (hH : H.IsHermitian) (i : n) :
    ((star (hH.eigenvectorUnitary : Matrix n n ℂ) * H * hH.eigenvectorUnitary) i i).re =
      hH.eigenvalues i := by
  have h := hH.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at h
  rw [h, diagonal_apply_eq]
  simp

omit [DecidableEq n] in
/-- **Log-sum-exp is convex.** For `a, b ≥ 0` with `a + b = 1`,
`log ∑ exp(a cᵢ + b dᵢ) ≤ a log ∑ exp cᵢ + b log ∑ exp dᵢ`. -/
theorem log_sum_exp_le [Nonempty n] (c d : n → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    log (∑ i, exp (a * c i + b * d i)) ≤ a * log (∑ i, exp (c i)) + b * log (∑ i, exp (d i)) := by
  set A := ∑ i, exp (c i)
  set B := ∑ i, exp (d i)
  have hA : 0 < A := sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty
  have hB : 0 < B := sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty
  set K := a * log A + b * log B
  have key : ∀ i, exp (a * c i + b * d i) ≤ (a * (exp (c i) / A) + b * (exp (d i) / B)) * exp K := by
    intro i
    have h := convexOn_exp.2 (Set.mem_univ (c i - log A)) (Set.mem_univ (d i - log B)) ha hb hab
    simp only [smul_eq_mul] at h
    have e1 : exp (c i - log A) = exp (c i) / A := by rw [exp_sub, exp_log hA]
    have e2 : exp (d i - log B) = exp (d i) / B := by rw [exp_sub, exp_log hB]
    rw [e1, e2] at h
    calc exp (a * c i + b * d i) = exp (a * (c i - log A) + b * (d i - log B)) * exp K := by
          rw [← exp_add]; congr 1; simp only [K]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h (exp_pos _).le
  have hsum : ∑ i, exp (a * c i + b * d i) ≤ exp K := by
    calc ∑ i, exp (a * c i + b * d i)
        ≤ ∑ i, (a * (exp (c i) / A) + b * (exp (d i) / B)) * exp K := sum_le_sum fun i _ ↦ key i
      _ = (a * (A / A) + b * (B / B)) * exp K := by
          rw [← sum_mul, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_div, ← sum_div]
      _ = exp K := by rw [div_self hA.ne', div_self hB.ne', mul_one, mul_one, hab, one_mul]
  calc log (∑ i, exp (a * c i + b * d i)) ≤ log (exp K) :=
        log_le_log (sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty) hsum
    _ = K := log_exp K

/-- The affine family `A + x B`. -/
noncomputable def affineFamily (A B : Matrix n n ℂ) (x : ℝ) : Matrix n n ℂ := A + (x : ℂ) • B

omit [Fintype n] [DecidableEq n] in
theorem affineFamily_isHermitian {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (x : ℝ) : (affineFamily A B x).IsHermitian := by
  refine hA.add ?_
  change ((x : ℂ) • B)ᴴ = (x : ℂ) • B
  rw [conjTranspose_smul, hB.eq, Complex.star_def, Complex.conj_ofReal]

omit [DecidableEq n] in
/-- The diagonal of a conjugated affine family is affine in the coupling. -/
theorem affineFamily_diag (A B V : Matrix n n ℂ) (x : ℝ) (i : n) :
    ((star V * affineFamily A B x * V) i i).re =
      ((star V * A * V) i i).re + x * ((star V * B * V) i i).re := by
  simp only [affineFamily, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]

/-- **Log-convexity.** For Hermitian `A, B` and real `β`, `x ↦ log Tr e^{-β (A + x B)}` is convex. -/
theorem convexOn_logGibbsTrace [Nonempty n] {A B : Matrix n n ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (β : ℝ) :
    ConvexOn ℝ Set.univ (fun x ↦ log (gibbsTrace (affineFamily A B x) β)) := by
  refine ⟨convex_univ, fun x₀ _ x₁ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set x := a * x₀ + b * x₁
  have hx := affineFamily_isHermitian hA hB x
  set V : unitary (Matrix n n ℂ) := hx.eigenvectorUnitary
  set α : n → ℝ := fun i ↦ ((star (V : Matrix n n ℂ) * A * V) i i).re
  set γ : n → ℝ := fun i ↦ ((star (V : Matrix n n ℂ) * B * V) i i).re
  have hZ : gibbsTrace (affineFamily A B x) β =
      ∑ i, exp (a * (-(β * (α i + x₀ * γ i))) + b * (-(β * (α i + x₁ * γ i)))) := by
    rw [gibbsTrace_eq_sum hx]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← eigen_diag_re hx i, affineFamily_diag]
    congr 1
    simp only [α, γ]
    generalize ((star (V : Matrix n n ℂ) * A * V) i i).re = p
    generalize ((star (V : Matrix n n ℂ) * B * V) i i).re = q
    have : a = 1 - b := by linarith
    simp only [x, this]
    ring
  have hP (y : ℝ) : ∑ i, exp (-(β * (α i + y * γ i))) ≤ gibbsTrace (affineFamily A B y) β := by
    have := peierls (affineFamily_isHermitian hA hB y) V β
    simpa only [affineFamily_diag] using this
  have hpos (y : ℝ) : 0 < ∑ i, exp (-(β * (α i + y * γ i))) :=
    sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty
  rw [hZ]
  refine (log_sum_exp_le _ _ ha hb hab).trans ?_
  gcongr
  · exact hP x₀
  · exact hP x₁

end CertifiedGaps.HeisenbergLadder.Ray
