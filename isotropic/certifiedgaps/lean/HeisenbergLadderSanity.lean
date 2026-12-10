/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import CertifiedGaps.Models.HeisenbergLadderPhysical

/-!
# Sanity checks on the definition of the physical ladder

`physicalHamiltonian Jperp L` (`Models/HeisenbergLadderPhysical.lean`) is the Hamiltonian of
`gap_of_inputs`. This file proves, about that definition and nothing else, the facts a reader
would check by hand to confirm that it is the periodic two-leg spin-½ Heisenberg ladder

  `H = Jperp ∑_j S_{0,j} · S_{1,j} + ∑_j ∑_a S_{a,j} · S_{a,j+1}`.

A rung state `p : Fin 2 × Fin 2` is `(spin on leg 0, spin on leg 1)`, with `0 = ↑` and `1 = ↓`.

* `spinExchange_apply`: `S · S` of two spins ½ (the matrix `∑_k spinHalf k ⊗ spinHalf k`) has
  diagonal entries `sᶻ sᶻ` and the flip-flop entry `½` between `↑↓` and `↓↑`, and nothing else.
* `spinExchange_singlet`, `spinExchange_triplet_up`, `spinExchange_triplet_zero`,
  `spinExchange_triplet_down`: the singlet has eigenvalue `-3/4` and the three triplet states
  `1/4`, the textbook spectrum of `S · S`.
* `legBond_apply`: the leg bond `∑_α legS α ⊗ legS α` between two rungs is `S · S` between the
  two leg-0 spins plus `S · S` between the two leg-1 spins, with the identity on the other leg.
  There are no cross-leg couplings.
* `physicalHamiltonian_diag`: the diagonal entry of `H` at a product state `σ` is the classical
  energy `∑_j ∑_a sᶻ sᶻ (along each leg) + Jperp ∑_j sᶻ sᶻ (across each rung)`, with neighbours
  `j` and `finRotate L j = j + 1 mod L`. This fixes which spins are coupled, with which sign and
  which strength.
* `physicalHamiltonian_allUp`: the state with all spins up is an eigenvector with energy
  `(2 + Jperp) L / 4` for `L ≥ 3`.
-/

open Matrix
open scoped Kronecker

namespace CertifiedGaps.HeisenbergLadder.Sanity

open SpinHalf

/-- `sᶻ` of one spin: `½` for `↑ = 0`, `-½` for `↓ = 1`. -/
noncomputable def sz (s : Fin 2) : ℂ := if s = 0 then 1 / 2 else -1 / 2

/-- `S · S` of two spins ½, as the matrix in the ladder's definition. -/
noncomputable def spinExchange : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ k, spinHalf k ⊗ₖ spinHalf k

/-- **The entries of `S · S`**: diagonal `sᶻ sᶻ`, `½` between `↑↓` and `↓↑`, zero elsewhere. -/
theorem spinExchange_apply (p q : Fin 2 × Fin 2) :
    spinExchange p q = if p = q then sz p.1 * sz p.2 else if q = (p.2, p.1) then 1 / 2 else 0 := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, e⟩ := q
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
    simp [spinExchange, sz, spinHalf, Fin.sum_univ_three, kroneckerMap_apply] <;> ring_nf <;>
    simp [Complex.ext_iff] <;> norm_num

/-- The singlet `(↑↓ - ↓↑)/√2` (unnormalized). -/
def singlet : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0

/-- The triplet state `↑↑`. -/
def tripletUp : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (0, 0) then 1 else 0

/-- The triplet state `(↑↓ + ↓↑)/√2` (unnormalized). -/
def tripletZero : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (0, 1) ∨ p = (1, 0) then 1 else 0

/-- The triplet state `↓↓`. -/
def tripletDown : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (1, 1) then 1 else 0

theorem spinExchange_singlet : spinExchange *ᵥ singlet = (-3 / 4 : ℂ) • singlet := by
  funext p
  obtain ⟨a, b⟩ := p
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, spinExchange_apply,
    Pi.smul_apply, smul_eq_mul]
  fin_cases a <;> fin_cases b <;> simp [singlet, sz] <;> norm_num

theorem spinExchange_triplet_up : spinExchange *ᵥ tripletUp = (1 / 4 : ℂ) • tripletUp := by
  funext p
  obtain ⟨a, b⟩ := p
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, spinExchange_apply,
    Pi.smul_apply, smul_eq_mul]
  fin_cases a <;> fin_cases b <;> simp [tripletUp, sz]
  all_goals norm_num

theorem spinExchange_triplet_zero : spinExchange *ᵥ tripletZero = (1 / 4 : ℂ) • tripletZero := by
  funext p
  obtain ⟨a, b⟩ := p
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, spinExchange_apply,
    Pi.smul_apply, smul_eq_mul]
  fin_cases a <;> fin_cases b <;> simp [tripletZero, sz] <;> norm_num

theorem spinExchange_triplet_down : spinExchange *ᵥ tripletDown = (1 / 4 : ℂ) • tripletDown := by
  funext p
  obtain ⟨a, b⟩ := p
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, spinExchange_apply,
    Pi.smul_apply, smul_eq_mul]
  fin_cases a <;> fin_cases b <;> simp [tripletDown, sz]
  all_goals norm_num

/-- `[x = y]` as a complex number. -/
def kd {X : Type*} [DecidableEq X] (x y : X) : ℂ := if x = y then 1 else 0

/-- **The leg bond couples each leg only to itself**: between rungs `r → t` and `s → u`, the
operator `∑_α legS α ⊗ legS α` is `S · S` on the leg-0 spins (identity on leg 1) plus `S · S` on the
leg-1 spins (identity on leg 0). -/
theorem legBond_apply (r s t u : Fin 2 × Fin 2) :
    (∑ α, legS α ⊗ₖ legS α) (r, s) (t, u) =
      spinExchange (r.1, s.1) (t.1, u.1) * (kd r.2 t.2 * kd s.2 u.2) +
        kd r.1 t.1 * kd s.1 u.1 * spinExchange (r.2, s.2) (t.2, u.2) := by
  simp only [Matrix.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_two, spinExchange,
    kroneckerMap_apply, legS, Fin.isValue, ite_true, one_ne_zero, ite_false, one_apply, kd]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

/-- **Diagonal entries**: at a product state `σ` the ladder's energy is the classical one, with
each leg spin coupled to the same leg on the next rung and the two spins of a rung coupled by
`Jperp`. -/
theorem physicalHamiltonian_diag (Jperp : ℝ) (L : ℕ) (σ : Fin L → Fin 2 × Fin 2) :
    physicalHamiltonian Jperp L σ σ =
      ∑ j : Fin L, (sz (σ j).1 * sz (σ (finRotate L j)).1 +
          sz (σ j).2 * sz (σ (finRotate L j)).2) +
        (Jperp : ℂ) * ∑ j : Fin L, sz (σ j).1 * sz (σ j).2 := by
  simp only [physicalHamiltonian, Matrix.add_apply, Matrix.sum_apply, siteOp_apply]
  simp only [bondOp, of_apply, ne_eq, implies_true, ite_true]
  rw [Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Matrix.sum_apply, legBond_apply]
    simp [spinExchange_apply, kd]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul]
    change (Jperp : ℂ) * spinExchange (σ j) (σ j) = _
    simp [spinExchange_apply]

/-- The configuration with every spin up. -/
def upConfig (L : ℕ) : Fin L → Fin 2 × Fin 2 := fun _ ↦ (0, 0)

/-- The product state with every spin up. -/
def allUp (L : ℕ) : (Fin L → Fin 2 × Fin 2) → ℂ := fun σ ↦ if σ = upConfig L then 1 else 0

theorem spinExchange_up (p : Fin 2 × Fin 2) :
    spinExchange p (0, 0) = if p = (0, 0) then 1 / 4 else 0 := by
  obtain ⟨a, b⟩ := p
  fin_cases a <;> fin_cases b <;> simp [spinExchange_apply, sz]
  all_goals norm_num

theorem legBond_up (r s : Fin 2 × Fin 2) :
    (∑ α, legS α ⊗ₖ legS α) (r, s) ((0, 0), (0, 0)) =
      if r = (0, 0) ∧ s = (0, 0) then 1 / 2 else 0 := by
  rw [legBond_apply]
  obtain ⟨a, b⟩ := r
  obtain ⟨c, e⟩ := s
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
    simp [spinExchange_up, kd]
  all_goals norm_num

/-- Off the all-up configuration, the all-up column of the ladder vanishes. -/
theorem physicalHamiltonian_apply_up_of_ne (Jperp : ℝ) (L : ℕ) (σ : Fin L → Fin 2 × Fin 2)
    (hσ : σ ≠ upConfig L) : physicalHamiltonian Jperp L σ (upConfig L) = 0 := by
  simp only [physicalHamiltonian, Matrix.add_apply, Matrix.sum_apply, siteOp_apply]
  rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
  · intro j _
    split_ifs with h
    · rw [Matrix.smul_apply, smul_eq_mul]
      change (Jperp : ℂ) * spinExchange (σ j) (0, 0) = 0
      rw [spinExchange_up]
      split_ifs with hj
      · exact absurd (funext fun i ↦ by
          by_cases hij : i = j
          · subst hij; exact hj
          · exact h i hij) hσ
      · rw [mul_zero]
    · rfl
  · intro j _
    simp only [bondOp, of_apply]
    split_ifs with h
    · rw [← Matrix.sum_apply]
      simp only [upConfig]
      rw [legBond_up]
      split_ifs with hjk
      · exact absurd (funext fun i ↦ by
          by_cases hij : i = j
          · subst hij; exact hjk.1
          by_cases hik : i = finRotate L j
          · subst hik; exact hjk.2
          exact h i hij hik) hσ
      · rfl
    · simp

/-- **The all-up state is an eigenvector** with energy `(2 + Jperp) L / 4`: `L` bonds per leg on
two legs at `¼` each, and `L` rungs at `Jperp / 4` each. -/
theorem physicalHamiltonian_allUp (Jperp : ℝ) (L : ℕ) :
    physicalHamiltonian Jperp L *ᵥ allUp L = ((2 + Jperp) * L / 4 : ℂ) • allUp L := by
  funext σ
  simp only [mulVec, dotProduct, allUp, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Pi.smul_apply, smul_eq_mul]
  by_cases hσ : σ = upConfig L
  · subst hσ
    rw [physicalHamiltonian_diag]
    simp [upConfig, sz]
    ring
  · rw [physicalHamiltonian_apply_up_of_ne Jperp L σ hσ]
    simp [hσ]

end CertifiedGaps.HeisenbergLadder.Sanity
