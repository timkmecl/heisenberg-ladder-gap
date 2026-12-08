/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import LadderStage3.Ints
import CertifiedGaps.Spectral.OperatorBounds
import CertifiedGaps.Ring.EnergyBound

/-!
# Energy bounds of the twisted ladder

`-12.93 n ≤ 8 H_n(g) ≤ 16.93 n` for the three twists (`ringC_bounds`), from the bound
`|bondE z - 2| ≤ 14.93` on one bond: a weighted Schur test with the weights `bondWeight`
(`abs_qform_bondC_sub`). The twist phase `z` only changes the phases of the leg flips, so the
absolute values of the entries, and hence the test, do not depend on the twist.
The true range of one bond is `[-12.928…, 6]`.
-/

open Matrix
open scoped Kronecker

namespace CertifiedGaps.HeisenbergLadder.Stage3

open CertifiedGaps.Trace CertifiedGaps.Trace.EisensteinInt CertifiedGaps.Spectral

/-- The bond over `ℂ`. -/
noncomputable def bondC (g : Fin 3) : Matrix (Rung × Rung) (Rung × Rung) ℂ :=
  (bondE (twistPhase g)).map toComplex

/-- The entries of every twisted bond have the absolute values of the untwisted one, and its
diagonal is untwisted. -/
theorem bondE_entries : ∀ (g : Fin 3) (p q : Rung × Rung),
    (bondE 1 p q).v = 0 ∧ normSq (bondE (twistPhase g) p q) = (bondE 1 p q).u ^ 2 ∧
      (p = q → (bondE (twistPhase g) p q).u = (bondE 1 p q).u ∧
        (bondE (twistPhase g) p q).v = (bondE 1 p q).v) := by
  decide +kernel

/-- The bond is Hermitian over `ℤ[ω]`. -/
theorem bondE_conj' : ∀ (g : Fin 3) (p q : Rung × Rung),
    (bondE (twistPhase g) q p).u = (conjHom (bondE (twistPhase g) p q)).u ∧
      (bondE (twistPhase g) q p).v = (conjHom (bondE (twistPhase g) p q)).v := by
  decide +kernel

theorem bondE_conj (g : Fin 3) (p q : Rung × Rung) :
    bondE (twistPhase g) q p = conjHom (bondE (twistPhase g) p q) :=
  EisensteinInt.ext (bondE_conj' g p q).1 (bondE_conj' g p q).2

theorem bondC_isHermitian (g : Fin 3) : (bondC g).IsHermitian := by
  ext p q
  rw [conjTranspose_apply, bondC, map_apply, map_apply, bondE_conj, toComplex_conj, star_star]

/-- The Schur weights on the `16` states of two rungs (`8 x₀ + 4 x₁ + 2 y₀ + y₁`). -/
def weightList : List ℕ :=
  [20, 32, 32, 408248, 32, 149439, 557675, 32, 32, 557675, 149439, 32, 408248, 32, 32, 20]

/-- The weight of a state of two rungs. -/
def bondWeight (p : Rung × Rung) : ℕ :=
  weightList.getD (8 * p.1.1 + 4 * p.1.2 + 2 * p.2.1 + p.2.2) 0

/-- The comparison matrix: the absolute values of `bondE - 2`. -/
def absBond (p q : Rung × Rung) : ℤ := |(bondE 1 p q).u - if p = q then 2 else 0|

theorem absBond_symm : ∀ p q, absBond p q = absBond q p := by decide +kernel

theorem bondWeight_pos : ∀ p, 0 < bondWeight p := by decide +kernel

/-- **The local Schur test**: `∑_q |B - 4|_{pq} w_q ≤ 14.93 w_p`. -/
theorem bond_rowSum : ∀ p, 100 * ∑ q, absBond p q * bondWeight q ≤ 1493 * bondWeight p := by
  decide +kernel

theorem norm_bondC_sub_le (g : Fin 3) (p q : Rung × Rung) :
    ‖(bondC g - ((2 : ℝ) : ℂ) • (1 : Matrix (Rung × Rung) (Rung × Rung) ℂ)) p q‖ ≤
      (absBond p q : ℝ) := by
  obtain ⟨hv, hn, hd⟩ := bondE_entries g p q
  rw [Matrix.sub_apply, Matrix.smul_apply, one_apply, bondC, map_apply, absBond]
  by_cases hpq : p = q
  · subst hpq
    have he : bondE 1 p p = ((bondE 1 p p).u : EisensteinInt) := by ext <;> simp [hv]
    rw [EisensteinInt.ext (hd rfl).1 (hd rfl).2]
    conv_lhs => rw [he, toComplex_intCast]
    simp only [ite_true, smul_eq_mul, mul_one, Int.cast_abs, Int.cast_sub]
    rw [show (((bondE 1 p p).u : ℤ) : ℂ) - ((2 : ℝ) : ℂ) = ((((bondE 1 p p).u : ℝ) - 2 : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  · simp only [hpq, ite_false, smul_zero, sub_zero, Int.cast_abs]
    have h2 := norm_toComplex_sq (bondE (twistPhase g) p q)
    rw [hn] at h2
    have h3 : ‖toComplex (bondE (twistPhase g) p q)‖ = |((bondE 1 p q).u : ℝ)| := by
      rw [← Real.sqrt_sq (norm_nonneg _), h2, ← Real.sqrt_sq_eq_abs]; push_cast; rfl
    rw [h3]

/-- **One bond**: `|bondE z - 2| ≤ 14.93` by the weighted Schur test. -/
theorem abs_qform_bondC_sub (g : Fin 3) (y : Rung × Rung → ℂ) :
    |qform (bondC g - ((2 : ℝ) : ℂ) • (1 : Matrix (Rung × Rung) (Rung × Rung) ℂ)) y| ≤
      1493 / 100 * nsq y := by
  refine abs_qform_le_of_schur (K := fun p q ↦ (absBond p q : ℝ))
    (q := fun p ↦ (bondWeight p : ℝ)) (norm_bondC_sub_le g) (fun p q ↦ by rw [absBond_symm])
    (fun p ↦ by exact_mod_cast bondWeight_pos p) (fun p ↦ ?_) y
  have h := bond_rowSum p
  have h' : (100 : ℝ) * ∑ q, (absBond p q : ℝ) * (bondWeight q : ℝ) ≤ 1493 * bondWeight p := by
    exact_mod_cast h
  linarith

/-- The bounds of one bond: `-12.93 ≤ bondC g ≤ 16.93`. -/
theorem bondC_bounds (g : Fin 3) (y : Rung × Rung → ℂ) :
    -(1293 / 100) * nsq y ≤ qform (bondC g) y ∧ qform (bondC g) y ≤ 1693 / 100 * nsq y := by
  have h := abs_qform_bondC_sub g y
  have hs : qform (((2 : ℝ) : ℂ) • (1 : Matrix (Rung × Rung) (Rung × Rung) ℂ)) y = 2 * nsq y := by
    rw [show (((2 : ℝ) : ℂ) • (1 : Matrix (Rung × Rung) (Rung × Rung) ℂ)) =
      ((2 : ℝ) : ℂ) • (1 : Matrix (Rung × Rung) (Rung × Rung) ℂ) from rfl]
    have := qform_smul_left (𝕜 := ℂ) (2 : ℝ) (1 : Matrix (Rung × Rung) (Rung × Rung) ℂ) y
    rw [qform_one] at this
    exact this
  rw [qform_sub_left, hs, abs_le] at h
  constructor <;> linarith [nsq_nonneg y]

/-- The ring over `ℂ`: `8 H_n(g)`. -/
noncomputable def ringC (n : ℕ) (g : Fin 3) : Matrix (Fin n → Rung) (Fin n → Rung) ℂ :=
  (ringE n g).map toComplex

theorem ringC_eq_twisted (n : ℕ) (g : Fin 3) :
    ringC n g = twistedRingHamiltonian (bondC 0) (bondC g) n :=
  twistedRingHamiltonian_map _ _ n toComplex.toAddMonoidHom

theorem ringC_isHermitian {n : ℕ} (hn : 2 ≤ n) (g : Fin 3) : (ringC n g).IsHermitian := by
  rw [ringC, ringE_map hn]
  exact (Magic.physicalTwisted_isHermitian 1 _ n).smul (by simp)

/-- **Energy bounds**: `-12.93 n ≤ 8 H_n(g) ≤ 16.93 n`. -/
theorem ringC_bounds {n : ℕ} (hn : 2 ≤ n) (g : Fin 3) (x : (Fin n → Rung) → ℂ) :
    n * -(1293 / 100) * nsq x ≤ qform (ringC n g) x ∧
      qform (ringC n g) x ≤ n * (1693 / 100) * nsq x := by
  rw [ringC_eq_twisted]
  exact ⟨le_qform_twistedRingHamiltonian hn (bondC_isHermitian 0) (bondC_isHermitian g)
      (fun y ↦ (bondC_bounds 0 y).1) (fun y ↦ (bondC_bounds g y).1) x,
    qform_twistedRingHamiltonian_le hn (bondC_isHermitian 0) (bondC_isHermitian g)
      (fun y ↦ (bondC_bounds 0 y).2) (fun y ↦ (bondC_bounds g y).2) x⟩

end CertifiedGaps.HeisenbergLadder.Stage3
