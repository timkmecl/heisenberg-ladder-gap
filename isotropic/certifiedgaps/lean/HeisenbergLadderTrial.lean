/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import CertifiedGaps.Models.HeisenbergLadderSanity
import CertifiedGaps.Models.HeisenbergLadderTrialData
import CertifiedGaps.Models.HeisenbergLadderGap
import CertifiedGaps.Transfer.MatrixProduct
import CertifiedGaps.Ring.Variational

/-!
# The 64-rung trial state as an integer inequality

`gap_of_inputs` (`Models/HeisenbergLadderGap.lean`) assumes `htrial`: some eigenvalue of the
physical ladder on `64` rungs lies below `-64 a`, `a = 115607/100000`. This file replaces that
assumption by one inequality between two integers computed from explicit data, so that the
matrix-product trial state, its energy formula and the variational principle are all checked by
the kernel and only an integer comparison remains.

* **Blocking.** Two neighbouring rungs form a cell (`blockEquiv`, rung `2m + k` is position `k`
  of cell `m`). Under this relabeling the physical ladder on `2N` rungs is a ring of `N` cells
  with the integer two-cell bond `bondI / 4` (`physicalHamiltonian_submatrix_block`): the cell
  term (leg bond inside the cell and both rung bonds) on the first cell, plus the leg bond from
  the second rung of a cell to the first rung of the next.
* **The trial state.** The periodic matrix-product state with cell tensors
  `cellTensor (r, s) = A r * B s`, from the integer tensors of `HeisenbergLadderTrialData.lean`.
  By `MPS.dotProduct_ringHamiltonian_mulVec` its energy on `32` cells is `32 Tr (T³⁰ O) / 4`
  and its norm `Tr T³²`.
* **The inequality.** `TrialInequality`: `100000 Tr (T³⁰ O) < -924856 Tr T³²`, i.e. energy per
  rung below `-a`. With the variational principle it gives `htrial` (`htrial_of_trialInequality`),
  hence `gap_of_table_and_trial`.

`TrialInequality` is a statement about explicit integer matrices (`1024 × 1024`, entries up to
about `2³⁰⁰⁰`). This file uses no compiled code and does not decide it: matrices here are
functions, so evaluating the powers needs a packed evaluator (as in `SeedKernel`). It is checked
outside Lean in exact integer arithmetic by `python/check_trial_int.py` of
github.com/timkmecl/heisenberg-ladder-gap, which reads the tensors from
`HeisenbergLadderTrialData.lean` and builds `bondI` literally as here (about one minute).
-/

open Matrix
open scoped Kronecker

namespace CertifiedGaps.HeisenbergLadder.Trial

open SpinHalf Sanity

/-- One rung: `(spin on leg 0, spin on leg 1)`, `0 = ↑`. -/
abbrev Rung := Fin 2 × Fin 2

/-! ### Blocking two rungs into a cell -/

/-- Rung `k + 2m` of a ring of `2N` rungs is position `k` of cell `m` of a ring of `N` cells. -/
def blockEquiv (N : ℕ) : (Fin N → Rung × Rung) ≃ (Fin (N * 2) → Rung) where
  toFun τ i := ![(τ (finProdFinEquiv.symm i).1).1, (τ (finProdFinEquiv.symm i).1).2]
    (finProdFinEquiv.symm i).2
  invFun σ m := (σ (finProdFinEquiv (m, 0)), σ (finProdFinEquiv (m, 1)))
  left_inv τ := by funext m; simp
  right_inv σ := by
    funext i
    obtain ⟨⟨m, k⟩, rfl⟩ := finProdFinEquiv.surjective i
    fin_cases k <;> simp

variable {N : ℕ}

theorem blockEquiv_apply (τ : Fin N → Rung × Rung) (m : Fin N) (k : Fin 2) :
    blockEquiv N τ (finProdFinEquiv (m, k)) = ![(τ m).1, (τ m).2] k := by
  simp only [blockEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]

/-- **Pairing.** A tensor product over rungs, relabeled by cells, is the tensor product over
cells of the Kronecker products of the two rung factors. -/
theorem piTensor_submatrix_block (f : Fin (N * 2) → Matrix Rung Rung ℂ) :
    (piTensor f).submatrix (blockEquiv N) (blockEquiv N) =
      piTensor fun m ↦ f (finProdFinEquiv (m, 0)) ⊗ₖ f (finProdFinEquiv (m, 1)) := by
  ext σ τ
  simp only [submatrix_apply, piTensor_apply, kroneckerMap_apply]
  rw [← Equiv.prod_comp finProdFinEquiv
    (fun i ↦ f i (blockEquiv N σ i) (blockEquiv N τ i)), Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  simp [Fin.prod_univ_two, blockEquiv_apply]

theorem finProdFinEquiv_ne (m : Fin N) : finProdFinEquiv (m, (0 : Fin 2)) ≠ finProdFinEquiv (m, 1) := by
  simp

/-- A one-rung operator, relabeled by cells. -/
theorem siteOp_submatrix_block (m : Fin N) (k : Fin 2) (X : Matrix Rung Rung ℂ) :
    (siteOp (finProdFinEquiv (m, k)) X).submatrix (blockEquiv N) (blockEquiv N) =
      siteOp m (if k = 0 then X ⊗ₖ (1 : Matrix Rung Rung ℂ) else (1 : Matrix Rung Rung ℂ) ⊗ₖ X) := by
  rw [siteOp, piTensor_submatrix_block, siteOp]
  congr 1
  funext m'
  by_cases hm : m' = m
  · subst hm; fin_cases k <;> simp
  · simp [hm]

/-- A bond inside a cell, relabeled by cells, is a one-cell operator. -/
theorem bondOp_inner_submatrix_block (m : Fin N) (X Y : Matrix Rung Rung ℂ) :
    (bondOp (finProdFinEquiv (m, 0)) (finProdFinEquiv (m, 1)) (X ⊗ₖ Y)).submatrix
        (blockEquiv N) (blockEquiv N) = siteOp m (X ⊗ₖ Y) := by
  rw [bondOp_kronecker (finProdFinEquiv_ne m), piTensor_submatrix_block, siteOp]
  congr 1
  funext m'
  by_cases hm : m' = m
  · subst hm; simp
  · simp [hm]

/-- A bond from the second rung of cell `m` to the first rung of cell `m' ≠ m`, relabeled by
cells, is a two-cell operator. -/
theorem bondOp_outer_submatrix_block {m m' : Fin N} (hmm : m ≠ m') (X Y : Matrix Rung Rung ℂ) :
    (bondOp (finProdFinEquiv (m, 1)) (finProdFinEquiv (m', 0)) (X ⊗ₖ Y)).submatrix
        (blockEquiv N) (blockEquiv N) =
      bondOp m m' (((1 : Matrix Rung Rung ℂ) ⊗ₖ X) ⊗ₖ (Y ⊗ₖ (1 : Matrix Rung Rung ℂ))) := by
  have hne : finProdFinEquiv (m, (1 : Fin 2)) ≠ finProdFinEquiv (m', 0) := by simp
  rw [bondOp_kronecker hne, piTensor_submatrix_block, bondOp_kronecker hmm]
  congr 1
  funext i
  by_cases him : i = m
  · subst him; simp [hmm]
  · by_cases him' : i = m'
    · subst him'; simp [him]
    · simp [him, him']

/-! ### Neighbours of rungs in cell coordinates -/

theorem finRotate_block_zero (m : Fin N) :
    finRotate (N * 2) (finProdFinEquiv (m, 0)) = finProdFinEquiv (m, 1) := by
  have hm := m.isLt
  rw [Fin.ext_iff, val_finRotate_eq_mod]
  simp only [finProdFinEquiv_apply_val, Fin.val_zero, Fin.val_one]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem finRotate_block_one (m : Fin N) :
    finRotate (N * 2) (finProdFinEquiv (m, 1)) = finProdFinEquiv (finRotate N m, 0) := by
  have hm := m.isLt
  rw [Fin.ext_iff, val_finRotate_eq_mod, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val,
    val_finRotate_eq_mod]
  simp only [Fin.val_zero, Fin.val_one, zero_add]
  rcases Nat.lt_or_ge ((m : ℕ) + 1) N with h | h
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]
    ring
  · have hN : (m : ℕ) + 1 = N := by omega
    rw [hN, Nat.mod_self, show 1 + 2 * (m : ℕ) + 1 = N * 2 by omega, Nat.mod_self]

theorem ne_finRotate (hN : 2 ≤ N) (m : Fin N) : m ≠ finRotate N m := by
  intro h
  have := congrArg Fin.val h
  rw [val_finRotate_eq_mod] at this
  have hm := m.isLt
  rcases Nat.lt_or_ge ((m : ℕ) + 1) N with h' | h'
  · rw [Nat.mod_eq_of_lt h'] at this; omega
  · rw [show (m : ℕ) + 1 = N by omega, Nat.mod_self] at this; omega

/-! ### Linearity -/

theorem submatrix_sum {ι α β γ δ : Type*} (s : Finset ι) (f : ι → Matrix α β ℂ) (r : γ → α)
    (c : δ → β) : (∑ i ∈ s, f i).submatrix r c = ∑ i ∈ s, (f i).submatrix r c := by
  ext x y
  simp [Matrix.sum_apply]

theorem siteOp_add' {d : Type} [Fintype d] [DecidableEq d] {L : ℕ} (j : Fin L)
    (X Y : Matrix d d ℂ) : siteOp j (X + Y) = siteOp j X + siteOp j Y := by
  ext σ τ
  simp only [siteOp_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem siteOp_sum' {d : Type} {ι : Type*} [Fintype d] [DecidableEq d] {L : ℕ} (j : Fin L)
    (s : Finset ι) (X : ι → Matrix d d ℂ) : siteOp j (∑ i ∈ s, X i) = ∑ i ∈ s, siteOp j (X i) := by
  ext σ τ
  simp only [siteOp_apply, Matrix.sum_apply]
  split_ifs <;> simp

theorem submatrix_add' {α β γ δ : Type*} (A B : Matrix α β ℂ) (r : γ → α) (c : δ → β) :
    (A + B).submatrix r c = A.submatrix r c + B.submatrix r c := by
  ext x y
  simp

/-- A one-cell operator written as a bond with the identity on the second cell. -/
theorem bondOp_kronecker_one {d : Type} [Fintype d] [DecidableEq d] {L : ℕ} {j k : Fin L}
    (hjk : j ≠ k) (X : Matrix d d ℂ) : bondOp j k (X ⊗ₖ (1 : Matrix d d ℂ)) = siteOp j X := by
  rw [bondOp_kronecker hjk, siteOp]
  congr 1
  funext i
  split_ifs <;> rfl

/-! ### The ladder as a ring of cells -/

/-- `S · S` along both legs between two rungs. -/
noncomputable def legBondC : Matrix (Rung × Rung) (Rung × Rung) ℂ := ∑ α, legS α ⊗ₖ legS α

/-- The cell term: leg bond inside the cell and the rung bonds of both rungs. -/
noncomputable def cellC : Matrix (Rung × Rung) (Rung × Rung) ℂ :=
  legBondC + spinExchange ⊗ₖ (1 : Matrix Rung Rung ℂ) + (1 : Matrix Rung Rung ℂ) ⊗ₖ spinExchange

/-- The leg bond from the second rung of a cell to the first rung of the next. -/
noncomputable def interC : Matrix ((Rung × Rung) × (Rung × Rung)) ((Rung × Rung) × (Rung × Rung)) ℂ :=
  ∑ α, ((1 : Matrix Rung Rung ℂ) ⊗ₖ legS α) ⊗ₖ (legS α ⊗ₖ (1 : Matrix Rung Rung ℂ))

/-- The two-cell bond: the cell term on the first cell plus the leg bond between the cells. -/
noncomputable def bondC : Matrix ((Rung × Rung) × (Rung × Rung)) ((Rung × Rung) × (Rung × Rung)) ℂ :=
  cellC ⊗ₖ (1 : Matrix (Rung × Rung) (Rung × Rung) ℂ) + interC

/-- **Blocking.** The physical ladder on `2N` rungs, relabeled by cells, is the ring of `N`
cells with bond `bondC`. -/
theorem physicalHamiltonian_submatrix_block (hN : 2 ≤ N) :
    (physicalHamiltonian 1 (N * 2)).submatrix (blockEquiv N) (blockEquiv N) =
      ringHamiltonian bondC N := by
  have hrung : ∀ j : Fin (N * 2),
      siteOp j (((1 : ℝ) : ℂ) • ∑ k, spinHalf k ⊗ₖ spinHalf k) = siteOp j spinExchange := by
    intro j; simp [spinExchange]
  simp only [physicalHamiltonian, hrung]
  rw [submatrix_add', submatrix_sum, submatrix_sum]
  simp only [submatrix_sum]
  rw [← Equiv.sum_comp finProdFinEquiv (fun j ↦ ∑ α, (bondOp j (finRotate (N * 2) j)
      (legS α ⊗ₖ legS α)).submatrix (blockEquiv N) (blockEquiv N)),
    ← Equiv.sum_comp finProdFinEquiv (fun j ↦ (siteOp j spinExchange).submatrix (blockEquiv N)
      (blockEquiv N)),
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, finRotate_block_zero, finRotate_block_one,
    bondOp_inner_submatrix_block, bondOp_outer_submatrix_block (ne_finRotate hN _),
    siteOp_submatrix_block, one_ne_zero, ite_false, ite_true]
  -- right side
  rw [ringHamiltonian]
  simp only [bondC, interC, bondOp_add, bondOp_sum, bondOp_kronecker_one (ne_finRotate hN _),
    cellC, legBondC, siteOp_add', siteOp_sum']
  simp only [Finset.sum_add_distrib]
  abel

/-! ### The integer bond -/

/-- `2 sᶻ` of one spin. -/
def sgI (s : Fin 2) : ℤ := if s = 0 then 1 else -1

/-- `4 S · S` of two spins ½, as an integer matrix. -/
def exI (p q : Rung) : ℤ := if p = q then sgI p.1 * sgI p.2 else if q = (p.2, p.1) then 2 else 0

/-- `[x = y]` as an integer. -/
def kdI {X : Type*} [DecidableEq X] (x y : X) : ℤ := if x = y then 1 else 0

/-- `4 ×` the leg bond between rungs `r → t` and `s → u`. -/
def legI (r s t u : Rung) : ℤ :=
  exI (r.1, s.1) (t.1, u.1) * (kdI r.2 t.2 * kdI s.2 u.2) +
    kdI r.1 t.1 * kdI s.1 u.1 * exI (r.2, s.2) (t.2, u.2)

/-- `4 ×` the cell term. -/
def cellI (c e : Rung × Rung) : ℤ :=
  legI c.1 c.2 e.1 e.2 + exI c.1 e.1 * kdI c.2 e.2 + kdI c.1 e.1 * exI c.2 e.2

/-- `4 ×` the two-cell bond: the cell term on the first cell plus the leg bond between cells. -/
def bondI : Matrix ((Rung × Rung) × (Rung × Rung)) ((Rung × Rung) × (Rung × Rung)) ℤ :=
  of fun p q ↦ cellI p.1 q.1 * kdI p.2 q.2 +
    kdI p.1.1 q.1.1 * kdI p.2.2 q.2.2 * legI p.1.2 p.2.1 q.1.2 q.2.1

theorem exI_cast (p q : Rung) : (exI p q : ℂ) = 4 * spinExchange p q := by
  rw [spinExchange_apply]
  obtain ⟨a, b⟩ := p
  obtain ⟨c, e⟩ := q
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;> simp [exI, sgI, sz]
  all_goals norm_num

theorem kdI_cast {X : Type*} [DecidableEq X] (x y : X) : (kdI x y : ℂ) = kd x y := by
  unfold kdI kd; split_ifs <;> simp

theorem one_apply_kd {X : Type*} [DecidableEq X] (x y : X) :
    (1 : Matrix X X ℂ) x y = kd x y := by
  simp [one_apply, kd]

theorem legI_cast (r s t u : Rung) : (legI r s t u : ℂ) = 4 * legBondC (r, s) (t, u) := by
  rw [legBondC, legBond_apply]
  simp only [legI, Int.cast_add, Int.cast_mul, exI_cast, kdI_cast]
  ring

theorem cellC_apply (c e : Rung × Rung) :
    cellC c e = legBondC (c.1, c.2) (e.1, e.2) + spinExchange c.1 e.1 * kd c.2 e.2 +
      kd c.1 e.1 * spinExchange c.2 e.2 := by
  simp [cellC, kroneckerMap_apply, one_apply_kd]

theorem interC_apply (p q : (Rung × Rung) × (Rung × Rung)) :
    interC p q = kd p.1.1 q.1.1 * kd p.2.2 q.2.2 * legBondC (p.1.2, p.2.1) (q.1.2, q.2.1) := by
  simp only [interC, legBondC, Matrix.sum_apply, kroneckerMap_apply, one_apply_kd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  ring

/-- **The integer bond** is `4 ×` the two-cell bond. -/
theorem bondI_map : bondI.map (↑) = (4 : ℂ) • bondC := by
  ext p q
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, bondC, Matrix.add_apply,
    kroneckerMap_apply, cellC_apply, interC_apply, one_apply_kd, bondI, of_apply, cellI,
    Int.cast_add, Int.cast_mul, legI_cast, exI_cast, kdI_cast]
  ring

theorem ringHamiltonian_bondI (N : ℕ) :
    ringHamiltonian (bondI.map (↑)) N = (4 : ℂ) • ringHamiltonian bondC N := by
  rw [bondI_map, ringHamiltonian, ringHamiltonian, Finset.smul_sum]
  simp only [bondOp_smul]

/-! ### The trial state and the inequality -/

/-- The tensor `A s` (`32 × 32` integers) of the trial state. -/
def tensorA (r : Rung) : Matrix (Fin 32) (Fin 32) ℤ :=
  of fun a b ↦ ((rawA.getD (128 * (a : ℕ) + 32 * (2 * (r.1 : ℕ) + r.2) + b) 0 : ℕ) : ℤ) - 8192

/-- The tensor `B s` (`32 × 32` integers) of the trial state. -/
def tensorB (r : Rung) : Matrix (Fin 32) (Fin 32) ℤ :=
  of fun a b ↦ ((rawB.getD (128 * (a : ℕ) + 32 * (2 * (r.1 : ℕ) + r.2) + b) 0 : ℕ) : ℤ) - 8192

/-- The cell tensor `A r * B s` of the trial state on two rungs `(r, s)`. -/
def cellTensor (c : Rung × Rung) : Matrix (Fin 32) (Fin 32) ℤ := tensorA c.1 * tensorB c.2

/-- `Tr (T³⁰ O)`: `32 ×` this is `4 ×` the energy of the trial state on `64` rungs. -/
def trialU : ℤ := trace (MPS.transfer cellTensor ^ 30 * MPS.insertion bondI cellTensor)

/-- `Tr T³²`: the squared norm of the trial state on `64` rungs. -/
def trialV : ℤ := trace (MPS.transfer cellTensor ^ 32)

/-- **The trial inequality**: energy per rung `trialU / (8 trialV)` below `-115607/100000`. -/
def TrialInequality : Prop := 100000 * trialU < -924856 * trialV

/-! ### The variational bound -/

theorem dotProduct_mulVec_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (H : Matrix β β ℂ) (φ : α → ℂ) :
    star (φ ∘ e.symm) ⬝ᵥ (H *ᵥ (φ ∘ e.symm)) = star φ ⬝ᵥ (H.submatrix e e *ᵥ φ) := by
  simp only [dotProduct, mulVec, submatrix_apply, Pi.star_apply, Function.comp_apply]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← e.sum_comp]
  simp

theorem dotProduct_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (φ : α → ℂ) :
    star (φ ∘ e.symm) ⬝ᵥ (φ ∘ e.symm) = star φ ⬝ᵥ φ := by
  simp only [dotProduct, Pi.star_apply, Function.comp_apply]
  rw [← e.sum_comp]
  simp

/-- **The trial inequality gives the trial eigenvalue** of `gap_of_inputs`. -/
theorem htrial_of_trialInequality (h : TrialInequality) :
    ∃ i, physicalSpectrum 1 64 i < -(115607 / 100000 * 64) := by
  set φ := MPS.vec cellTensor 32
  have hH := physicalHamiltonian_isHermitian 1 (32 * 2)
  obtain ⟨i, hi⟩ := exists_eigenvalue_lt_of_re_dotProduct_lt hH (φ ∘ (blockEquiv 32).symm)
    (E := -(115607 / 100000 * 64)) (by
      rw [dotProduct_mulVec_equiv, dotProduct_equiv, physicalHamiltonian_submatrix_block (by norm_num)]
      have h4 : ringHamiltonian bondC 32 = (1 / 4 : ℂ) • ringHamiltonian (bondI.map (↑)) 32 := by
        rw [ringHamiltonian_bondI, smul_smul]; norm_num
      rw [h4, smul_mulVec, dotProduct_smul, MPS.dotProduct_ringHamiltonian_mulVec _ _
        (by norm_num), MPS.dotProduct_vec]
      have hU : ((100000 : ℤ) : ℝ) * (trialU : ℝ) < ((-924856 : ℤ) : ℝ) * (trialV : ℝ) := by
        exact_mod_cast h
      simp only [smul_eq_mul, trialU, trialV] at hU ⊢
      simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, mul_zero, sub_zero]
      norm_num at hU ⊢
      nlinarith)
  exact ⟨i, hi⟩

/-- **Gap from the trace table and one integer inequality.** -/
theorem gap_of_table_and_trial (htab : Magic.LadderTable) (ht : TrialInequality) {L : ℕ}
    (hL : 32 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum 1 L) (Real.log 17.15473 / (99 / 5)) :=
  Magic.gap_of_inputs htab (htrial_of_trialInequality ht) hL hLe

end CertifiedGaps.HeisenbergLadder.Trial
