/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import LadderStage3.Symm
import CertifiedGaps.Heisenberg.ThermalPacked60

/-!
# A ring of integer bonds as a banded matrix

States of `n` rungs are numbered `x = ∑ⱼ code(σⱼ) 4ʲ` (`stateNum`). For integer bond tables `T`
(bulk) and `Tc` (closing bond), the matrix `α I - ∑ⱼ T_{j,j+1}` is the banded matrix
`ringBandT n α T Tc` relabelled by the numbers (`ringBandT_matrix`). Every bond contributes one
band for each change `Δ = (Δ₁, Δ₂)` of the codes of its two rungs, with offset
`Δ₁ 4ʲ + Δ₂ 4ᵏ` and entries `-T(p, p + Δ)` split by sign; bands whose entries all vanish are
dropped.
-/

open Matrix Finset

namespace CertifiedGaps.HeisenbergLadder.Stage3

open CertifiedGaps.Trace.Packed CertifiedGaps.SpinOneHeisenberg
  CertifiedGaps.SpinOneHeisenberg.ThermalPacked

/-! ### Numbers of states -/

/-- The code `b + 2a` of a rung. -/
abbrev code (r : Rung) : ℕ := (rungNum r : ℕ)

/-- Digit `j` of a number in base `4`. -/
def dig (x j : ℕ) : ℕ := x / 4 ^ j % 4

theorem stateNum_val {n : ℕ} (σ : Fin n → Rung) :
    ((stateNum n σ : ℕ) : ℤ) = ∑ i, (code (σ i) : ℤ) * 4 ^ (i : ℕ) := by
  rw [stateNum, Equiv.trans_apply, finFunctionFinEquiv_apply]
  push_cast
  rfl

theorem dig_stateNum {n : ℕ} (σ : Fin n → Rung) (j : Fin n) : dig (stateNum n σ) j = code (σ j) := by
  have := finFunctionFinEquiv_symm_apply_val (m := 4) (stateNum n σ) j
  rw [stateNum, Equiv.trans_apply, Equiv.symm_apply_apply] at this
  rw [dig, stateNum, Equiv.trans_apply, ← this]
  rfl

theorem code_lt (r : Rung) : code r < 4 := (rungNum r).isLt

/-- Changing two rungs changes the number by the differences of the place values. -/
theorem stateNum_update₂ {n : ℕ} (σ : Fin n → Rung) {j k : Fin n} (hjk : j ≠ k) (a b : Rung) :
    ((stateNum n (Function.update (Function.update σ j a) k b) : ℕ) : ℤ) =
      stateNum n σ + ((code a : ℤ) - code (σ j)) * 4 ^ (j : ℕ) +
        ((code b : ℤ) - code (σ k)) * 4 ^ (k : ℕ) := by
  rw [stateNum_val, stateNum_val]
  have h : ∀ i, (code (Function.update (Function.update σ j a) k b i) : ℤ) * 4 ^ (i : ℕ) =
      (code (σ i) : ℤ) * 4 ^ (i : ℕ) + (if i = j then ((code a : ℤ) - code (σ j)) * 4 ^ (j : ℕ)
        else 0) + (if i = k then ((code b : ℤ) - code (σ k)) * 4 ^ (k : ℕ) else 0) := by
    intro i
    by_cases hk : i = k
    · subst hk; simp [Ne.symm hjk]; ring
    · by_cases hj : i = j
      · subst hj; simp [hk]; ring
      · simp [hk, hj]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem stateNum_inj {n : ℕ} {σ τ : Fin n → Rung} :
    ((stateNum n σ : ℕ) : ℤ) = stateNum n τ ↔ σ = τ := by
  constructor
  · intro h; exact (stateNum n).injective (Fin.ext (by exact_mod_cast h))
  · rintro rfl; rfl

theorem sum_states {n : ℕ} {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ σ : Fin n → Rung, f (stateNum n σ) = ∑ k ∈ Finset.range (4 ^ n), f k := by
  rw [(stateNum n).sum_comp (fun k ↦ f k), Fin.sum_univ_eq_sum_range]

/-! ### Bands of one bond -/

/-- The rung with a given code (taken mod `4`). -/
def codeR (z : ℤ) : Rung := rungNum.symm ⟨z.toNat % 4, Nat.mod_lt _ (by norm_num)⟩

theorem code_codeR {z : ℤ} (h0 : 0 ≤ z) (h4 : z < 4) : (code (codeR z) : ℤ) = z := by
  rw [code, codeR, Equiv.apply_symm_apply]
  simp only
  omega

theorem codeR_code (r : Rung) : codeR (code r) = r := by
  rw [codeR, code]
  apply rungNum.injective
  rw [Equiv.apply_symm_apply]
  ext
  simp only [Int.toNat_natCast]
  exact Nat.mod_eq_of_lt (rungNum r).isLt

/-- A table entry indexed by codes (`0` off the codes). -/
def tabN (T : Matrix (Rung × Rung) (Rung × Rung) ℤ) (a b c e : ℕ) : ℤ :=
  if a < 4 ∧ b < 4 ∧ c < 4 ∧ e < 4 then T (codeR a, codeR b) (codeR c, codeR e) else 0

theorem tabN_code (T : Matrix (Rung × Rung) (Rung × Rung) ℤ) (a b c e : Rung) :
    tabN T (code a) (code b) (code c) (code e) = T (a, b) (c, e) := by
  rw [tabN, ite_eq_left ⟨code_lt a, code_lt b, code_lt c, code_lt e⟩, codeR_code, codeR_code,
    codeR_code, codeR_code]

/-- The changes `Δ ≠ 0` of the codes of two rungs. -/
def deltas : List (ℤ × ℤ) :=
  ((List.range 7).flatMap fun a ↦ (List.range 7).map fun b ↦ ((a : ℤ) - 3, (b : ℤ) - 3)).filter
    (· ≠ (0, 0))

/-- The codes `a + Δ₁`, `b + Δ₂` are codes. -/
def OkΔ (a b : ℕ) (Δ : ℤ × ℤ) : Prop :=
  0 ≤ (a : ℤ) + Δ.1 ∧ (a : ℤ) + Δ.1 < 4 ∧ 0 ≤ (b : ℤ) + Δ.2 ∧ (b : ℤ) + Δ.2 < 4

instance (a b : ℕ) (Δ : ℤ × ℤ) : Decidable (OkΔ a b Δ) := by unfold OkΔ; infer_instance

/-- The entry `T(p, p + Δ)` at the codes `p = (a, b)`. -/
def entryΔ (T : Matrix (Rung × Rung) (Rung × Rung) ℤ) (Δ : ℤ × ℤ) (a b : ℕ) : ℤ :=
  if OkΔ a b Δ then tabN T a b ((a : ℤ) + Δ.1).toNat ((b : ℤ) + Δ.2).toNat else 0

/-- The offset `Δ₁ 4ʲ + Δ₂ 4ᵏ`. -/
def offZ (j k : ℕ) (Δ : ℤ × ℤ) : ℤ := Δ.1 * 4 ^ j + Δ.2 * 4 ^ k

/-- The band of the change `Δ` on the bond `j, k`: the positive parts of `T(p, p + Δ)`
(`neg = true`, entries `-T⁺` of the matrix `-T`) or of `-T(p, p + Δ)` (`neg = false`). -/
def bondHop (n j k : ℕ) (T : Matrix (Rung × Rung) (Rung × Rung) ℤ) (Δ : ℤ × ℤ) (neg : Bool) :
    Hop where
  up := decide (0 < offZ j k Δ)
  off := (offZ j k Δ).natAbs
  mask := (List.range (4 ^ n)).map fun x ↦
    (if neg then entryΔ T Δ (dig x j) (dig x k) else -entryΔ T Δ (dig x j) (dig x k)).toNat

/-- The state after the change `Δ` on the bond `j, k`. -/
def updΔ {n : ℕ} (j k : Fin n) (Δ : ℤ × ℤ) (σ : Fin n → Rung) : Fin n → Rung :=
  Function.update (Function.update σ j (codeR (code (σ j) + Δ.1))) k (codeR (code (σ k) + Δ.2))

/-- **The band of one change, entry by entry.** -/
theorem bondHop_term {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (T : Matrix (Rung × Rung) (Rung × Rung) ℤ)
    (Δ : ℤ × ℤ) (neg : Bool) (σ τ : Fin n → Rung) :
    (if (stateNum n τ : ℕ) = (bondHop n j k T Δ neg).nb (stateNum n σ) then
      ((bondHop n j k T Δ neg).mask.getD (stateNum n σ) 0 : ℤ) else 0) =
      if OkΔ (code (σ j)) (code (σ k)) Δ ∧ τ = updΔ j k Δ σ then
        ((if neg then entryΔ T Δ (code (σ j)) (code (σ k))
          else -entryΔ T Δ (code (σ j)) (code (σ k))).toNat : ℤ) else 0 := by
  have hx := (stateNum n σ).isLt
  have hm : (bondHop n j k T Δ neg).mask.getD (stateNum n σ) 0 =
      (if neg then entryΔ T Δ (code (σ j)) (code (σ k))
        else -entryΔ T Δ (code (σ j)) (code (σ k))).toNat := by
    rw [bondHop, getD_map_range _ _ _ _ hx, dig_stateNum, dig_stateNum]
  rw [hm]
  by_cases hok : OkΔ (code (σ j)) (code (σ k)) Δ
  · have hok' := hok
    obtain ⟨h1, h2, h3, h4⟩ := hok
    have he : ((stateNum n (updΔ j k Δ σ) : ℕ) : ℤ) = stateNum n σ + offZ j k Δ := by
      rw [updΔ, stateNum_update₂ σ hjk, code_codeR h1 h2, code_codeR h3 h4, offZ]
      ring
    have hnb : (((bondHop n j k T Δ neg).nb (stateNum n σ) : ℕ) : ℤ) =
        stateNum n σ + offZ j k Δ := by
      have hnn : (0 : ℤ) ≤ stateNum n σ + offZ j k Δ := by rw [← he]; positivity
      simp only [Hop.nb, bondHop]
      by_cases hpos : 0 < offZ j k Δ
      · simp only [hpos, decide_true, ite_true]
        push_cast
        rw [abs_of_pos hpos]
      · have hle' : (((offZ j k Δ).natAbs : ℕ) : ℤ) ≤ ((stateNum n σ : ℕ) : ℤ) := by
          rw [Int.natCast_natAbs, abs_of_nonpos (not_lt.1 hpos)]; linarith
        have hle : (offZ j k Δ).natAbs ≤ (stateNum n σ : ℕ) := by exact_mod_cast hle'
        simp only [hpos, decide_false, ite_false, Bool.false_eq_true]
        push_cast [hle]
        rw [abs_of_nonpos (not_lt.1 hpos)]
        ring
    have hiff : (stateNum n τ : ℕ) = (bondHop n j k T Δ neg).nb (stateNum n σ) ↔
        τ = updΔ j k Δ σ := by
      rw [← stateNum_inj (σ := τ) (τ := updΔ j k Δ σ), he, ← Nat.cast_inj (R := ℤ), hnb]
    simp only [hiff, hok', true_and]
  · have h0 : entryΔ T Δ (code (σ j)) (code (σ k)) = 0 := by rw [entryΔ, if_neg hok]
    simp [h0, hok]

theorem deltas_nodup : deltas.Nodup := by decide

theorem mem_deltas : ∀ a b c e : Fin 4,
    (((c : ℕ) : ℤ) - (a : ℕ), ((e : ℕ) : ℤ) - (b : ℕ)) ∈ deltas ↔ (a, b) ≠ (c, e) := by decide

theorem ne_zero_of_mem_deltas {Δ : ℤ × ℤ} (h : Δ ∈ deltas) : Δ ≠ (0, 0) :=
  (List.mem_filter.1 h).2 |> of_decide_eq_true

/-- A sum over a list without repetitions with at most one nonzero term. -/
theorem sum_map_ite_unique {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup) (c : α)
    (P : α → Prop) [DecidablePred P] (Q : Prop) [Decidable Q] (hP : ∀ x ∈ l, P x ↔ x = c ∧ Q)
    (f : α → ℤ) : (l.map fun x ↦ if P x then f x else 0).sum = if Q ∧ c ∈ l then f c else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons, ih hl.2 (fun x hx ↦ hP x (List.mem_cons_of_mem _ hx))]
    have ha := hP a List.mem_cons_self
    by_cases hac : a = c
    · subst hac
      have : ¬(Q ∧ a ∈ l) := fun h ↦ hl.1 h.2
      by_cases hQ : Q <;> simp_all
    · have : ¬P a := fun h ↦ hac (ha.1 h).1
      simp only [this, ite_false, zero_add, List.mem_cons, Ne.symm hac, false_or]

/-- The change from `σ` to `τ` on the bond `j, k`. -/
def deltaOf {n : ℕ} (j k : Fin n) (σ τ : Fin n → Rung) : ℤ × ℤ :=
  ((code (τ j) : ℤ) - code (σ j), (code (τ k) : ℤ) - code (σ k))

/-- `τ` is the change `Δ` of `σ` exactly for `Δ = τ - σ` on the bond, with `τ = σ` elsewhere. -/
theorem okΔ_upd_iff {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (σ τ : Fin n → Rung) (Δ : ℤ × ℤ) :
    (OkΔ (code (σ j)) (code (σ k)) Δ ∧ τ = updΔ j k Δ σ) ↔
      (Δ = deltaOf j k σ τ ∧ ∀ i, i ≠ j → i ≠ k → σ i = τ i) := by
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, rfl⟩
    refine ⟨?_, fun i hij hik ↦ ?_⟩
    · have ej : updΔ j k Δ σ j = codeR (code (σ j) + Δ.1) := by
        rw [updΔ, Function.update_of_ne hjk, Function.update_self]
      have ek : updΔ j k Δ σ k = codeR (code (σ k) + Δ.2) := by
        rw [updΔ, Function.update_self]
      rw [deltaOf, ej, ek, code_codeR h1 h2, code_codeR h3 h4]
      ext <;> simp
    · rw [updΔ, Function.update_of_ne hik, Function.update_of_ne hij]
  · rintro ⟨rfl, hag⟩
    have hj := code_lt (τ j)
    have hk := code_lt (τ k)
    refine ⟨⟨by simp [deltaOf], by simp [deltaOf], by simp [deltaOf], by simp [deltaOf]⟩,
      funext fun i ↦ ?_⟩
    by_cases hik : i = k
    · subst hik; rw [updΔ, Function.update_self, deltaOf]; simp [codeR_code]
    · by_cases hij : i = j
      · subst hij
        rw [updΔ, Function.update_of_ne hik, Function.update_self, deltaOf]; simp [codeR_code]
      · rw [updΔ, Function.update_of_ne hik, Function.update_of_ne hij, hag i hij hik]

theorem deltaOf_mem_iff {n : ℕ} (j k : Fin n) (σ τ : Fin n → Rung) :
    deltaOf j k σ τ ∈ deltas ↔ (σ j, σ k) ≠ (τ j, τ k) := by
  have h := mem_deltas (rungNum (σ j)) (rungNum (σ k)) (rungNum (τ j)) (rungNum (τ k))
  rw [deltaOf]
  convert h using 1
  simp only [ne_eq, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq]

theorem entryΔ_deltaOf {n : ℕ} (j k : Fin n) (T : Matrix (Rung × Rung) (Rung × Rung) ℤ)
    (σ τ : Fin n → Rung) :
    entryΔ T (deltaOf j k σ τ) (code (σ j)) (code (σ k)) = T (σ j, σ k) (τ j, τ k) := by
  have hj := code_lt (τ j)
  have hk := code_lt (τ k)
  rw [entryΔ, if_pos (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [deltaOf] <;> omega)]
  simp only [deltaOf, add_sub_cancel, Int.toNat_natCast]
  exact tabN_code T _ _ _ _

/-- **The bands of one bond, entry by entry**: the bands of all changes `Δ` give the entry
`-T(σ, τ)` off the diagonal, when `τ = σ` away from the bond. -/
theorem bond_bands_sum {n : ℕ} {j k : Fin n} (hjk : j ≠ k)
    (T : Matrix (Rung × Rung) (Rung × Rung) ℤ) (σ τ : Fin n → Rung) :
    (deltas.map fun Δ ↦ if (stateNum n τ : ℕ) = (bondHop n j k T Δ false).nb (stateNum n σ) then
      ((bondHop n j k T Δ false).mask.getD (stateNum n σ) 0 : ℤ) else 0).sum -
    (deltas.map fun Δ ↦ if (stateNum n τ : ℕ) = (bondHop n j k T Δ true).nb (stateNum n σ) then
      ((bondHop n j k T Δ true).mask.getD (stateNum n σ) 0 : ℤ) else 0).sum =
      if (∀ i, i ≠ j → i ≠ k → σ i = τ i) ∧ (σ j, σ k) ≠ (τ j, τ k) then
        -T (σ j, σ k) (τ j, τ k) else 0 := by
  simp only [bondHop_term hjk]
  rw [sum_map_ite_unique deltas_nodup (deltaOf j k σ τ) _ (∀ i, i ≠ j → i ≠ k → σ i = τ i)
      (fun Δ _ ↦ okΔ_upd_iff hjk σ τ Δ),
    sum_map_ite_unique deltas_nodup (deltaOf j k σ τ) _ (∀ i, i ≠ j → i ≠ k → σ i = τ i)
      (fun Δ _ ↦ okΔ_upd_iff hjk σ τ Δ)]
  simp only [deltaOf_mem_iff, entryΔ_deltaOf, Bool.false_eq_true, ite_false, ite_true]
  split_ifs
  · omega
  · simp

/-! ### The ring -/

/-- The table of bond `j` of a ring of `n` rungs: `Tc` on the closing bond `n - 1 → 0`. -/
def tabOf (n j : ℕ) (T Tc : Matrix (Rung × Rung) (Rung × Rung) ℤ) :
    Matrix (Rung × Rung) (Rung × Rung) ℤ :=
  if j + 1 = n then Tc else T

/-- The cyclic successor of `j` in a ring of `n` rungs. -/
def succOf (n j : ℕ) : ℕ := if j + 1 = n then 0 else j + 1

/-- The diagonal `α - ∑ⱼ T_j(p, p)` at the number `x`. -/
def ringDiagT (n : ℕ) (α : ℤ) (T Tc : Matrix (Rung × Rung) (Rung × Rung) ℤ) (x : ℕ) : ℤ :=
  α - ((List.range n).map fun j ↦ tabN (tabOf n j T Tc) (dig x j) (dig x (succOf n j))
    (dig x j) (dig x (succOf n j))).sum

/-- A band with a nonzero entry. -/
def nonzeroHop (h : Hop) : Bool := h.mask.any (· != 0)

/-- **The banded matrix `α I - ∑ⱼ T_{j,j+1}`** on the numbers of the states of `n` rungs. -/
def ringBandT (n : ℕ) (α : ℤ) (T Tc : Matrix (Rung × Rung) (Rung × Rung) ℤ) : Band where
  pos := (List.range (4 ^ n)).map fun x ↦ (ringDiagT n α T Tc x).toNat
  neg := (List.range (4 ^ n)).map fun x ↦ (-ringDiagT n α T Tc x).toNat
  hops := ((List.range n).flatMap fun j ↦
    deltas.map fun Δ ↦ bondHop n j (succOf n j) (tabOf n j T Tc) Δ true).filter nonzeroHop
  phops := ((List.range n).flatMap fun j ↦
    deltas.map fun Δ ↦ bondHop n j (succOf n j) (tabOf n j T Tc) Δ false).filter nonzeroHop

/-- The entry of one band in the row `x` and the column `y`. -/
def hopTerm (x y : ℕ) (h : Hop) : ℤ := if y = h.nb x then (h.mask.getD x 0 : ℤ) else 0

theorem getD_eq_zero_of_not_nonzero {h : Hop} (hz : nonzeroHop h = false) (x : ℕ) :
    h.mask.getD x 0 = 0 := by
  rw [nonzeroHop, List.any_eq_false] at hz
  rw [List.getD_eq_getElem?_getD]
  cases hx : h.mask[x]? with
  | none => rfl
  | some v =>
    have := hz v (List.mem_of_getElem? hx)
    simpa using this

/-- Dropping the zero bands does not change the entries. -/
theorem sum_filter_nonzero (L : List Hop) (x y : ℕ) :
    ((L.filter nonzeroHop).map (hopTerm x y)).sum = (L.map (hopTerm x y)).sum := by
  induction L with
  | nil => rfl
  | cons h L ih =>
    by_cases hz : nonzeroHop h = true
    · rw [List.filter_cons_of_pos hz, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
    · rw [List.filter_cons_of_neg hz, List.map_cons, List.sum_cons, ih, hopTerm,
        getD_eq_zero_of_not_nonzero (by simpa using hz)]
      simp

theorem succOf_val {n : ℕ} (j : Fin n) : succOf n j = (finRotate n j : ℕ) := by
  rw [succOf, val_finRotate]

/-- The bands of a list of bonds, summed bond by bond. -/
theorem sum_bonds (n : ℕ) (T Tc : Matrix (Rung × Rung) (Rung × Rung) ℤ) (neg : Bool) (x y : ℕ) :
    (((List.range n).flatMap fun j ↦
      deltas.map fun Δ ↦ bondHop n j (succOf n j) (tabOf n j T Tc) Δ neg).map (hopTerm x y)).sum =
      ∑ j : Fin n, (deltas.map fun Δ ↦
        hopTerm x y (bondHop n j (finRotate n j) (tabOf n j T Tc) Δ neg)).sum := by
  rw [sum_map_flatMap, list_sum_range, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [List.map_map, succOf_val]
  rfl

/-- **The banded matrix, entry by entry**: `α δ_{στ} - ∑ⱼ T_{j,j+1}(σ, τ)`. -/
theorem ringBandT_entry {n : ℕ} (hn : 2 ≤ n) (α : ℤ) (T Tc : Matrix (Rung × Rung) (Rung × Rung) ℤ)
    (σ τ : Fin n → Rung) :
    (ringBandT n α T Tc).matrix (4 ^ n) (stateNum n σ) (stateNum n τ) =
      (if σ = τ then α else 0) - twistedRingHamiltonian T Tc n σ τ := by
  have hx := (stateNum n σ).isLt
  simp only [Band.matrix, ringBandT]
  change _ - ((_ : List Hop).map (hopTerm _ _)).sum + ((_ : List Hop).map (hopTerm _ _)).sum = _
  rw [sum_filter_nonzero, sum_filter_nonzero, sum_bonds, sum_bonds, sub_add_eq_add_sub,
    add_sub_assoc, ← Finset.sum_sub_distrib]
  have hbond : ∀ j : Fin n,
      (deltas.map fun Δ ↦ hopTerm (stateNum n σ) (stateNum n τ)
        (bondHop n j (finRotate n j) (tabOf n j T Tc) Δ false)).sum -
      (deltas.map fun Δ ↦ hopTerm (stateNum n σ) (stateNum n τ)
        (bondHop n j (finRotate n j) (tabOf n j T Tc) Δ true)).sum =
      if (∀ i, i ≠ j → i ≠ finRotate n j → σ i = τ i) ∧ (σ j, σ (finRotate n j)) ≠
        (τ j, τ (finRotate n j)) then -tabOf n j T Tc (σ j, σ (finRotate n j)) (τ j, τ (finRotate n j))
        else 0 :=
    fun j ↦ bond_bands_sum (ne_finRotate hn j) _ σ τ
  rw [Finset.sum_congr rfl fun j _ ↦ hbond j]
  simp only [twistedRingHamiltonian, Matrix.sum_apply, bondOp, of_apply]
  by_cases hστ : σ = τ
  · subst hστ
    simp only [ite_true, ne_eq, not_true_eq_false, and_false, ite_false, Finset.sum_const_zero,
      add_zero, implies_true]
    rw [getD_map_range _ _ _ _ hx, getD_map_range _ _ _ _ hx, Int.toNat_sub_toNat_neg, ringDiagT,
      list_sum_range, ← Fin.sum_univ_eq_sum_range]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [succOf_val, dig_stateNum, dig_stateNum, tabN_code, tabOf]
  · simp only [hστ, ite_false, zero_sub]
    rw [if_neg (fun h ↦ hστ ((stateNum n).injective h)), ← Finset.sum_neg_distrib]
    simp only [zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hag : ∀ i, i ≠ j → i ≠ finRotate n j → σ i = τ i
    · have hpair : (σ j, σ (finRotate n j)) ≠ (τ j, τ (finRotate n j)) := by
        intro hp
        simp only [Prod.mk.injEq] at hp
        refine hστ (funext fun i ↦ ?_)
        by_cases h1 : i = j
        · rw [h1, hp.1]
        · by_cases h2 : i = finRotate n j
          · rw [h2, hp.2]
          · exact hag i h1 h2
      rw [if_pos ⟨hag, hpair⟩, if_pos hag, tabOf]
    · rw [if_neg (fun h ↦ hag h.1), if_neg hag, neg_zero]

end CertifiedGaps.HeisenbergLadder.Stage3
