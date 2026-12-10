/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import CertifiedGaps.Models.HeisenbergLadderTrial
import LadderEval

/-!
# The trial inequality from a compiled run

`LadderEval` (core Lean) computes `Tr (T³⁰ O)` and `Tr T³²` with arrays. This file proves that the
arrays represent the matrices of `HeisenbergLadderTrial.lean` (`traces_eq`), so that
`TrialInequality` follows from `LadderEval.check = true` (`trialInequality_of_check`).
-/

open Matrix

-- Simprocs would try to evaluate the closed array definitions (`transferArr`, `cells`, ...) at
-- elaboration time; every proof here is symbolic.
set_option simprocs false

namespace CertifiedGaps.LadderCompiled

/-! ### Arrays as matrices -/

theorem sumTo_eq (f : ℕ → ℤ) (k : ℕ) (acc : ℤ) :
    LadderEval.sumTo f k acc = acc + ∑ l ∈ Finset.range k, f l := by
  induction k generalizing acc with
  | zero => simp [LadderEval.sumTo]
  | succ k ih => rw [LadderEval.sumTo, ih, Finset.sum_range_succ]; ring

theorem get_ofFun {n : ℕ} (f : ℕ → ℕ → ℤ) {i j : ℕ} (hi : i < n) (hj : j < n) :
    LadderEval.get n (LadderEval.ofFun n f) i j = f i j := by
  have hk : i * n + j < n * n := by nlinarith
  have hn : 0 < n := by omega
  simp only [LadderEval.get, LadderEval.ofFun, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    hk, dite_true, Option.getD_some]
  congr 1
  · rw [show i * n + j = j + n * i by ring, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hj,
      zero_add]
  · rw [show i * n + j = j + n * i by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

/-- An `n × n` row-major array as a matrix. -/
def toM (n : ℕ) (a : Array ℤ) : Matrix (Fin n) (Fin n) ℤ := of fun i j ↦ LadderEval.get n a i j

theorem toM_apply (n : ℕ) (a : Array ℤ) (i j : Fin n) : toM n a i j = LadderEval.get n a i j :=
  rfl

theorem toM_mul (n : ℕ) (a b : Array ℤ) : toM n (LadderEval.mul n a b) = toM n a * toM n b := by
  ext i j
  simp only [toM, LadderEval.mul, of_apply, Matrix.mul_apply]
  rw [get_ofFun _ i.2 j.2, sumTo_eq, zero_add, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [LadderEval.transpose, get_ofFun _ j.2 l.2]

theorem traceMul_eq (n : ℕ) (a b : Array ℤ) : LadderEval.traceMul n a b = trace (toM n a * toM n b) := by
  simp only [LadderEval.traceMul, sumTo_eq, zero_add, trace, diag, Matrix.mul_apply, toM, of_apply]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ LadderEval.get n a i j * LadderEval.get n b j i)]

theorem trace_submatrix_equiv {n m : Type*} [Fintype n] [Fintype m] (M : Matrix n n ℤ) (e : m ≃ n) :
    trace (M.submatrix e e) = trace M := by
  simp only [trace, diag, submatrix_apply]
  exact e.sum_comp (fun i ↦ M i i)

theorem submatrix_pow_equiv {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (M : Matrix n n ℤ) (e : m ≃ n) (k : ℕ) : (M.submatrix e e) ^ k = (M ^ k).submatrix e e := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, submatrix_mul_equiv, ← pow_succ]

open HeisenbergLadder.Trial
open LadderEval (tensorArr cells cell pairs pair exN kdN legN cellN bondN transferArr wArr
  insertionArr powers traces check)

/-! ### The tensors -/

theorem rawA_eq : HeisenbergLadder.Trial.rawA = LadderEval.rawA := rfl
theorem rawB_eq : HeisenbergLadder.Trial.rawB = LadderEval.rawB := rfl

/-- Rung code `2 leg0 + leg1`. -/
def rc (r : Rung) : ℕ := 2 * (r.1 : ℕ) + r.2
/-- Cell code `4 rc₁ + rc₂`. -/
def cc (c : Rung × Rung) : ℕ := 4 * rc c.1 + rc c.2
/-- Pair code `16 cc₁ + cc₂`. -/
def pc (p : (Rung × Rung) × (Rung × Rung)) : ℕ := 16 * cc p.1 + cc p.2

theorem rc_lt (r : Rung) : rc r < 4 := by unfold rc; omega
theorem cc_lt (c : Rung × Rung) : cc c < 16 := by unfold cc; have := rc_lt c.1; have := rc_lt c.2; omega
theorem pc_lt (p : (Rung × Rung) × (Rung × Rung)) : pc p < 256 := by
  unfold pc; have := cc_lt p.1; have := cc_lt p.2; omega

theorem cc_div (c : Rung × Rung) : cc c / 4 = rc c.1 := by
  have := rc_lt c.2; unfold cc; omega
theorem cc_mod (c : Rung × Rung) : cc c % 4 = rc c.2 := by
  have := rc_lt c.2; unfold cc; omega
theorem pc_div (p : (Rung × Rung) × (Rung × Rung)) : pc p / 16 = cc p.1 := by
  have := cc_lt p.2; unfold pc; omega
theorem pc_mod (p : (Rung × Rung) × (Rung × Rung)) : pc p % 16 = cc p.2 := by
  have := cc_lt p.2; unfold pc; omega

theorem tensorA_eq (r : Rung) : tensorA r = toM 32 (tensorArr LadderEval.rawA (rc r)) := by
  ext a b
  rw [toM_apply, tensorArr, get_ofFun _ a.2 b.2, tensorA, of_apply, rawA_eq, rc]

theorem tensorB_eq (r : Rung) : tensorB r = toM 32 (tensorArr LadderEval.rawB (rc r)) := by
  ext a b
  rw [toM_apply, tensorArr, get_ofFun _ a.2 b.2, tensorB, of_apply, rawB_eq, rc]

theorem cell_eq {k : ℕ} (hk : k < 16) :
    cell k = LadderEval.mul 32 (tensorArr LadderEval.rawA (k / 4)) (tensorArr LadderEval.rawB (k % 4)) := by
  simp only [cell, cells, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hk, dite_true,
    Option.getD_some]

theorem cellTensor_eq (c : Rung × Rung) : cellTensor c = toM 32 (cell (cc c)) := by
  rw [cell_eq (cc_lt c), toM_mul, cellTensor, tensorA_eq, tensorB_eq, cc_div, cc_mod]

theorem pair_eq {P : ℕ} (hP : P < 256) :
    pair P = LadderEval.mul 32 (cell (P / 16)) (cell (P % 16)) := by
  simp only [pair, pairs, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hP, dite_true,
    Option.getD_some]

theorem pairTensor_eq (p : (Rung × Rung) × (Rung × Rung)) :
    toM 32 (pair (pc p)) = cellTensor p.1 * cellTensor p.2 := by
  rw [pair_eq (pc_lt p), toM_mul, cellTensor_eq, cellTensor_eq, pc_div, pc_mod]

/-! ### The bond -/

theorem exN_rc : ∀ p q : Rung, exN (rc p) (rc q) = exI p q := by decide
theorem kdN_rc : ∀ x y : Rung, kdN (rc x) (rc y) = kdI x y := by decide
theorem kdN_cc : ∀ x y : Rung × Rung, kdN (cc x) (cc y) = kdI x y := by decide
theorem legN_rc : ∀ r s t u : Rung, legN (rc r) (rc s) (rc t) (rc u) = legI r s t u := by decide
theorem cellN_cc : ∀ c e : Rung × Rung, cellN (cc c) (cc e) = cellI c e := by decide

theorem bondN_pc (p q : (Rung × Rung) × (Rung × Rung)) : bondN (pc p) (pc q) = bondI p q := by
  simp only [bondN, pc_div, pc_mod, cc_div, cc_mod, cellN_cc, kdN_cc, kdN_rc, legN_rc, bondI,
    of_apply]

/-! ### Codes as equivalences -/

/-- Rungs `≃ Fin 4`, with value `rc`. -/
def rE : Rung ≃ Fin (2 * 2) := finProdFinEquiv
/-- Cells `≃ Fin 16`, with value `cc`. -/
def cE : Rung × Rung ≃ Fin (4 * 4) := (rE.prodCongr rE).trans finProdFinEquiv
/-- Cell pairs `≃ Fin 256`, with value `pc`. -/
def pE : (Rung × Rung) × (Rung × Rung) ≃ Fin (16 * 16) := (cE.prodCongr cE).trans finProdFinEquiv
/-- `Fin 32 × Fin 32 ≃ Fin 1024`: the index `(i, j)` of a `32 ⊗ 32` matrix is `32 i + j`. -/
def eD : Fin 32 × Fin 32 ≃ Fin 1024 := finProdFinEquiv

theorem rE_val (r : Rung) : (rE r : ℕ) = rc r := by
  simp only [rE, finProdFinEquiv_apply_val, rc]; ring
theorem cE_val (c : Rung × Rung) : (cE c : ℕ) = cc c := by
  simp only [cE, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, finProdFinEquiv_apply_val,
    rE_val, cc]; ring
theorem pE_val (p : (Rung × Rung) × (Rung × Rung)) : (pE p : ℕ) = pc p := by
  simp only [pE, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, finProdFinEquiv_apply_val,
    cE_val, pc]; ring

theorem sum_cc (f : ℕ → ℤ) : ∑ c : Rung × Rung, f (cc c) = ∑ k ∈ Finset.range 16, f k := by
  rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp cE (fun k : Fin (4 * 4) ↦ f k)]
  simp only [cE_val]

theorem sum_pc (f : ℕ → ℤ) :
    ∑ p : (Rung × Rung) × (Rung × Rung), f (pc p) = ∑ k ∈ Finset.range 256, f k := by
  rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp pE (fun k : Fin (16 * 16) ↦ f k)]
  simp only [pE_val]

theorem eD_val (x : Fin 32 × Fin 32) : (eD x : ℕ) = x.2 + 32 * x.1 :=
  finProdFinEquiv_apply_val x
theorem eD_div (x : Fin 32 × Fin 32) : (eD x : ℕ) / 32 = x.1 := by
  have := x.2.2; rw [eD_val]; omega
theorem eD_mod (x : Fin 32 × Fin 32) : (eD x : ℕ) % 32 = x.2 := by
  have := x.2.2; rw [eD_val]; omega

/-! ### The transfer matrix and the insertion -/

theorem transfer_eq : MPS.transfer cellTensor = (toM 1024 transferArr).submatrix eD eD := by
  ext x y
  rw [submatrix_apply, toM_apply, transferArr, get_ofFun _ (eD x).2 (eD y).2, sumTo_eq, zero_add,
    eD_div, eD_div, eD_mod, eD_mod, ← sum_cc, MPS.transfer, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [kroneckerMap_apply, cellTensor_eq, toM_apply, toM_apply]

theorem wArr_get (q : (Rung × Rung) × (Rung × Rung)) (a b : Fin 32) :
    LadderEval.get 32 (wArr.getD (pc q) #[]) a b =
      ∑ P ∈ Finset.range 256, bondN P (pc q) * LadderEval.get 32 (pair P) a b := by
  rw [wArr, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dif_pos (pc_lt q), Option.getD_some,
    get_ofFun _ a.2 b.2, sumTo_eq, zero_add]

theorem pair_get (p : (Rung × Rung) × (Rung × Rung)) (a b : Fin 32) :
    LadderEval.get 32 (pair (pc p)) a b = (cellTensor p.1 * cellTensor p.2) a b := by
  rw [← pairTensor_eq, toM_apply]

theorem insertion_eq :
    MPS.insertion bondI cellTensor = (toM 1024 insertionArr).submatrix eD eD := by
  ext x y
  rw [submatrix_apply, toM_apply, insertionArr, get_ofFun _ (eD x).2 (eD y).2, sumTo_eq, zero_add,
    eD_div, eD_div, eD_mod, eD_mod, ← sum_pc, MPS.insertion, Matrix.sum_apply]
  conv_lhs => enter [2, c]; rw [Matrix.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [wArr_get, ← sum_pc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul, bondN_pc, pair_get, pair_get]
  ring

/-! ### The traces -/

theorem toM_powers (T : Array ℤ) :
    toM 1024 (powers T).1 = toM 1024 T ^ 30 ∧ toM 1024 (powers T).2 = toM 1024 T ^ 2 := by
  simp only [powers, toM_mul]
  generalize toM 1024 T = M
  constructor
  · simp only [← pow_two, ← pow_mul, ← pow_add]
    norm_num
  · rw [pow_two]

theorem traces_formula : traces = (LadderEval.traceMul 1024 (powers transferArr).1 insertionArr,
    LadderEval.traceMul 1024 (powers transferArr).1 (powers transferArr).2) := rfl

theorem pow32_split {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℤ) :
    M ^ 32 = M ^ 30 * M ^ 2 := by
  rw [← pow_add]

theorem traces_eq : traces = (trialU, trialV) := by
  rw [traces_formula, traceMul_eq, traceMul_eq, (toM_powers _).1, (toM_powers _).2, trialU, trialV,
    pow32_split, transfer_eq, insertion_eq, submatrix_pow_equiv, submatrix_mul_equiv,
    trace_submatrix_equiv, submatrix_pow_equiv, submatrix_mul_equiv, trace_submatrix_equiv]

theorem lt_of_checkOf {p : ℤ × ℤ} {u v : ℤ} (hp : p = (u, v)) (h : LadderEval.checkOf p = true) :
    100000 * u < -924856 * v := by
  subst hp
  exact of_decide_eq_true h

/-- **The bridge.** A compiled run returning `check = true` proves `TrialInequality`. -/
theorem trialInequality_of_check (h : check = true) : TrialInequality :=
  lt_of_checkOf traces_eq h

end CertifiedGaps.LadderCompiled
