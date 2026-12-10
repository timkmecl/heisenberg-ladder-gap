/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import LadderRay.Model
import LadderRay.Table

/-!
# The interval table from grid enclosures

**Theorem** (`tableOK_sound`). If the grid enclosures `D` hold (`GridHolds D`) and the rational check
`TableOK D iv` passes, then for every coupling `x ∈ [x₀, x₁]` of the interval `iv`, the shifted traces
`e^{-b a(x) n} Tr e^{-b H_n(g; x)}`, `a(x) = a₀ + a₁ x`, obey the interval table of `iv.seed` strictly.

`TableOK` is decidable: for each of the nine entries it finds the four grid enclosures, forms the box of
`BoxData`, and compares the table ends with `expLo` of the lower end and `expHi` of the upper end.
-/

open Real Finset

namespace CertifiedGaps.HeisenbergLadder.Ray

open CertifiedGaps

/-- A grid enclosure holds: `lo ≤ log Tr e^{-b H_n(g; x)} ≤ hi`. -/
def GridEntry.Holds (e : GridEntry) : Prop :=
  (e.lo : ℝ) ≤ logZ e.mode e.g e.n e.b e.x ∧ logZ e.mode e.g e.n e.b e.x ≤ e.hi

/-- All grid enclosures of a list hold. -/
def GridHolds (D : List GridEntry) : Prop := ∀ e ∈ D, e.Holds

/-- The grid enclosure at `(mode, x, b, n, g)`, if the list has one. -/
def lookup (D : List GridEntry) (m : Mode) (x b : ℚ) (n : ℕ) (g : Fin 3) : Option GridEntry :=
  D.find? fun e ↦ decide (e.mode = m ∧ e.x = x ∧ e.b = b ∧ e.n = n ∧ e.g = g)

theorem lookup_spec {D : List GridEntry} {m : Mode} {x b : ℚ} {n : ℕ} {g : Fin 3} {e : GridEntry}
    (h : lookup D m x b n g = some e) :
    e ∈ D ∧ e.mode = m ∧ e.x = x ∧ e.b = b ∧ e.n = n ∧ e.g = g := by
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  simp only [decide_eq_true_eq] at h2
  exact ⟨h1, h2⟩

/-- The box data of one table entry of an interval. -/
def boxOf (D : List GridEntry) (iv : RayInterval) (n : ℕ) (g : Fin 3) : Option BoxData :=
  match lookup D iv.mode iv.xm iv.b n g, lookup D iv.mode iv.x0 iv.b n g,
    lookup D iv.mode iv.x1 iv.b n g, lookup D iv.mode iv.xp iv.b n g with
  | some em, some e0, some e1, some ep =>
    some ⟨iv.xm, iv.x0, iv.x1, iv.xp, em.hi, e0.lo, e0.hi, e1.lo, e1.hi, ep.hi, iv.b * n, iv.a0, iv.a1⟩
  | _, _, _, _ => none

/-- The rational check of one table entry. -/
def EntryOK (D : List GridEntry) (iv : RayInterval) (n : ℕ) (g : Fin 3) : Prop :=
  match boxOf D iv n g, iv.seed.table.lo g n, iv.seed.table.hi g n with
  | some B, some lo, some hi =>
    B.Ordered ∧ |floorD B.lower| ≤ 8 ∧ |ceilD B.upper| ≤ 8 ∧ lo < expLo B.lower ∧ expHi B.upper < hi
  | _, _, _ => False

instance (D : List GridEntry) (iv : RayInterval) (n : ℕ) (g : Fin 3) :
    Decidable (EntryOK D iv n g) := by
  unfold EntryOK
  split <;> infer_instance

/-- The rational check of the interval table. -/
def TableOK (D : List GridEntry) (iv : RayInterval) : Prop :=
  iv.seed.table.lengths = [4, 6, 8] ∧ ∀ n ∈ [4, 6, 8], ∀ g : Fin 3, EntryOK D iv n g

instance (D : List GridEntry) (iv : RayInterval) : Decidable (TableOK D iv) := by
  unfold TableOK; infer_instance

/-- The shifted trace of the family at coupling `x`. -/
noncomputable def shiftedZ (iv : RayInterval) (x : ℝ) (g : Fin 3) (n : ℕ) : ℝ :=
  shiftedTrace iv.b (iv.a0 + iv.a1 * x) n (gibbsTrace (family iv.mode g n x) iv.b)

theorem shiftedZ_eq_exp (iv : RayInterval) (x : ℝ) (g : Fin 3) (n : ℕ) :
    shiftedZ iv x g n =
      exp (logZ iv.mode g n iv.b x - (iv.b * n : ℚ) * (iv.a0 + iv.a1 * x)) := by
  have hpos : 0 < gibbsTrace (family iv.mode g n x) iv.b :=
    gibbsTrace_pos (family_isHermitian _ _ _ _) _
  rw [shiftedZ, shiftedTrace, logZ, exp_sub, exp_log hpos]
  push_cast
  rw [div_eq_inv_mul, ← exp_neg]
  congr 2
  ring

/-- **The interval table.** -/
theorem tableOK_sound {D : List GridEntry} (hD : GridHolds D) {iv : RayInterval}
    (hT : TableOK D iv) {x : ℝ} (hx0 : (iv.x0 : ℝ) ≤ x) (hx1 : x ≤ iv.x1) :
    iv.seed.table.HoldsStrict (shiftedZ iv x) := by
  obtain ⟨hlen, hall⟩ := hT
  intro n hn g c
  rw [hlen] at hn
  have hE := hall n hn g
  unfold EntryOK at hE
  -- unpack the box
  unfold boxOf at hE
  rcases hm : lookup D iv.mode iv.xm iv.b n g with _ | em <;> rw [hm] at hE
  · exact hE.elim
  rcases h0 : lookup D iv.mode iv.x0 iv.b n g with _ | e0 <;> rw [h0] at hE
  · exact hE.elim
  rcases h1 : lookup D iv.mode iv.x1 iv.b n g with _ | e1 <;> rw [h1] at hE
  · exact hE.elim
  rcases hp : lookup D iv.mode iv.xp iv.b n g with _ | ep <;> rw [hp] at hE
  · exact hE.elim
  rcases hlo : iv.seed.table.lo g n with _ | lo <;> rw [hlo] at hE
  · exact hE.elim
  rcases hhi : iv.seed.table.hi g n with _ | hi <;> rw [hhi] at hE
  · exact hE.elim
  simp only at hE
  set B : BoxData :=
    ⟨iv.xm, iv.x0, iv.x1, iv.xp, em.hi, e0.lo, e0.hi, e1.lo, e1.hi, ep.hi, iv.b * n, iv.a0, iv.a1⟩
  obtain ⟨hord, hL4, hU4, hlo', hhi'⟩ := hE
  -- the enclosures at the four grid points
  have enc (e : GridEntry) (y : ℚ) (he : lookup D iv.mode y iv.b n g = some e) :
      (e.lo : ℝ) ≤ logZ iv.mode g n iv.b y ∧ logZ iv.mode g n iv.b y ≤ e.hi := by
    obtain ⟨hmem, h1, h2, h3, h4, h5⟩ := lookup_spec he
    have := hD e hmem
    simp only [GridEntry.Holds, h1, h2, h3, h4, h5] at this
    exact this
  have em' := enc em _ hm
  have e0' := enc e0 _ h0
  have e1' := enc e1 _ h1
  have ep' := enc ep _ hp
  have hbox := B.sound hord (convexOn_logZ iv.mode g n iv.b) em'.2 e0'.1 e0'.2 e1'.1 e1'.2 ep'.2
    hx0 hx1
  have hval : shiftedZ iv x g n = exp (logZ iv.mode g n iv.b x - B.c * (B.a0 + B.a1 * x)) :=
    shiftedZ_eq_exp iv x g n
  constructor
  · intro hc
    obtain rfl : lo = c := Option.some.inj hc
    rw [hval]
    calc (lo : ℝ) < expLo B.lower := by exact_mod_cast hlo'
      _ ≤ exp B.lower := expLo_le hL4
      _ ≤ _ := exp_le_exp.2 hbox.1
  · intro hc
    obtain rfl : hi = c := Option.some.inj hc
    rw [hval]
    calc _ ≤ exp B.upper := exp_le_exp.2 hbox.2
      _ ≤ expHi B.upper := le_expHi hU4
      _ < hi := by exact_mod_cast hhi'

end CertifiedGaps.HeisenbergLadder.Ray
