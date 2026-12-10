/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import LadderStage3.Fast

/-!
# The representative on numbers, precompiled

`PackedEval.repNumF` computes the representative with digit arithmetic on the state numbers;
it equals `repNum` (`repNumF_eq`).
-/

namespace CertifiedGaps.HeisenbergLadder.Stage3

open PackedEval (dig4 numOf trCode idxOf orbitNums minStep repNumF)

theorem stateNum_nat {n : ℕ} (σ : Fin n → Rung) :
    (stateNum n σ : ℕ) = ∑ i : Fin n, code (σ i) * 4 ^ (i : ℕ) := by
  exact_mod_cast stateNum_val σ

theorem numOf_eq (n : ℕ) (d : ℕ → ℕ) : numOf n d = ∑ i : Fin n, d i * 4 ^ (i : ℕ) := by
  rw [numOf, Fin.sum_univ_eq_sum_range (fun i ↦ d i * 4 ^ i)]
  induction n with
  | zero => simp
  | succ m ih => rw [List.sum_range_succ, ih, Finset.sum_range_succ]

theorem code_tr : ∀ (f s : Bool) (r : Rung),
    code ((if s then swapRung else 1) ((if f then flipRung else 1) r)) = trCode f s (code r) := by
  decide

theorem finRotate_val {n : ℕ} (j : Fin n) : ((finRotate n j : Fin n) : ℕ) = ((j : ℕ) + 1) % n := by
  have := j.neZero
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

theorem finRotate_pow_val {n : ℕ} (k : ℕ) (j : Fin n) :
    (((finRotate n ^ k) j : Fin n) : ℕ) = ((j : ℕ) + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt j.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_val, ih, add_comm _ 1, Nat.add_mod_mod]
    congr 1; omega

theorem relabel_pow_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) (σ : Fin n → Rung) (i : Fin n) :
    ((relabel π ^ k) σ) i = σ ((π ^ k) i) := by
  induction k generalizing σ with
  | zero => rfl
  | succ k ih => rw [pow_succ, Equiv.Perm.mul_apply, ih, relabel_apply, pow_succ',
      Equiv.Perm.mul_apply]

theorem orbit_apply {n : ℕ} (k : ℕ) (r f s : Bool) (σ : Fin n → Rung) (i : Fin n) :
    (((if s then onsite swapRung else 1) * (if f then onsite flipRung else 1) *
        (if r then relabel Fin.revPerm else 1) * relabel (finRotate n) ^ k :
        Equiv.Perm (Fin n → Rung)) σ) i =
      (if s then swapRung else 1) ((if f then flipRung else 1)
        (σ ((finRotate n ^ k) ((if r then Fin.revPerm else 1) i)))) := by
  simp only [Equiv.Perm.mul_apply]
  cases s <;> cases f <;> cases r <;>
    simp [onsite_apply, relabel_apply, relabel_pow_apply]

theorem stateNum_orbit {n : ℕ} (k : ℕ) (r f s : Bool) (σ : Fin n → Rung) :
    (stateNum n (((if s then onsite swapRung else 1) * (if f then onsite flipRung else 1) *
        (if r then relabel Fin.revPerm else 1) * relabel (finRotate n) ^ k :
        Equiv.Perm (Fin n → Rung)) σ) : ℕ) =
      numOf n fun i ↦ trCode f s (dig4 (stateNum n σ) (idxOf n k r i)) := by
  rw [stateNum_nat, numOf_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [orbit_apply, code_tr]
  congr 2
  set j := (finRotate n ^ k) ((if r then Fin.revPerm else 1) i)
  have hj : (j : ℕ) = idxOf n k r i := by
    rw [finRotate_pow_val, idxOf]
    cases r <;> simp [Fin.val_rev, Nat.sub_sub, add_comm]
  rw [← hj]
  exact (dig_stateNum σ j).symm

theorem foldl_lexStep {n : ℕ} (l : List (Fin n → Rung)) (a : ℕ × (Fin n → Rung))
    (ha : a.1 = stateNum n a.2) :
    (l.foldl lexStep a).1 = (l.map fun b ↦ (stateNum n b : ℕ)).foldl minStep a.1 ∧
      (l.foldl lexStep a).1 = stateNum n (l.foldl lexStep a).2 := by
  induction l generalizing a with
  | nil => exact ⟨rfl, ha⟩
  | cons b l ih =>
    rw [List.foldl_cons, List.map_cons, List.foldl_cons]
    have hs : (lexStep a b).1 = minStep a.1 (stateNum n b) := by
      unfold lexStep minStep; split_ifs <;> rfl
    have h' : (lexStep a b).1 = stateNum n (lexStep a b).2 := by
      unfold lexStep; split_ifs; rfl; exact ha
    rw [← hs]
    exact ih _ h'

theorem map_quad {α β : Type*} (L : List ℕ) (G : ℕ → Bool → Bool → Bool → α) (φ : α → β) :
    (L.flatMap fun k ↦ [false, true].flatMap fun r ↦ [false, true].flatMap fun f ↦
      [false, true].map fun s ↦ G k r f s).map φ =
    L.flatMap fun k ↦ [false, true].flatMap fun r ↦ [false, true].flatMap fun f ↦
      [false, true].map fun s ↦ φ (G k r f s) := by
  simp [List.map_flatMap]

theorem orbitNums_eq {n : ℕ} (σ : Fin n → Rung) :
    orbitNums n (stateNum n σ) = ((orbitPerms n).map (· σ)).map fun b ↦ (stateNum n b : ℕ) := by
  rw [List.map_map, orbitPerms, map_quad]
  simp only [Function.comp_apply, stateNum_orbit]
  rfl

theorem repNumF_eq (n x : ℕ) : repNumF n x = repNum n x := by
  unfold repNumF repNum
  split_ifs with h
  · set σ := (stateNum n).symm ⟨x, h⟩
    have hx : x = stateNum n σ := by simp [σ]
    have := (foldl_lexStep ((orbitPerms n).map (· σ)) ((stateNum n σ : ℕ), σ) rfl)
    rw [ladderRep, ← this.2, this.1, hx, orbitNums_eq]
  · rfl

/-- **The packed totals with the precompiled recursion and representative.** The twists are
selected by `if`, so that a run evaluates only the one asked for (the arguments of `![⋯]` would
all be evaluated). -/
def packedTotalLF (n : ℕ) (g : Fin 3) : Option ℤ :=
  if (g : ℕ) = 0 then
    (packedTotalF ladderParams (bandU n 0) (repNumF n) (4 ^ n) ladderCoeffs).map (↑)
  else if (g : ℕ) = 1 then
    (packedTotalF ladderParams (bandU n 1) (repNumF n) (4 ^ n) ladderCoeffs).map (↑)
  else packedTotalEF ladderParams (bandC n) (repNumF n) (4 ^ n) ladderCoeffs

theorem packedTotalLF_eq (n : ℕ) (g : Fin 3) : packedTotalLF n g = packedTotalL n g := by
  have h : repNumF n = repNum n := funext (repNumF_eq n)
  fin_cases g <;> simp [packedTotalLF, packedTotalL, packedTotalF_eq, packedTotalEF_eq, h]

end CertifiedGaps.HeisenbergLadder.Stage3
