/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import Mathlib

/-!
# Interval boxes from a convex function, and rational bounds on `exp`

**Interval box** (`intervalBox_sound`). Let `φ` be convex on `ℝ`, `x₋ < x₀ < x₁ < x₊` rational grid points
with enclosures `lᵥ ≤ φ(xᵥ) ≤ hᵥ`, and `α(x) = a₀ + a₁ x`, `c` real. Then for every `x ∈ [x₀, x₁]`,
`lowerBox ≤ φ(x) - c α(x) ≤ upperBox`, with
* `upperBox = max (h₀ - c α(x₀)) (h₁ - c α(x₁))` (the chord);
* `lowerBox = max_w min (g_w(x₀), g_w(x₁))` over `w ∈ {0, 1, w*}`, where
  `g_w = (1 - w) λ₋ + w λ₊ - c α` and `λ₋`, `λ₊` are the extended secants through `(x₋, h₋)`, `(x₀, l₀)` and
  `(x₁, l₁)`, `(x₊, h₊)` (Corollary *interval table* of the paper; the choice of `w` reproduces the minimum of
  `max(λ₋, λ₊) - c α` on `[x₀, x₁]`).

**Exp bounds** (`expLo_le`, `le_expHi`). Rational lower and upper bounds on `exp q` for `|q| ≤ 8`: the Taylor
polynomial of degree `< 24` at `q/8` with Mathlib's remainder bound `Real.exp_bound`, raised to the fourth
power (eighth power), after rounding `q` outward to a multiple of `2⁻⁸⁰` (relative accuracy about `10⁻²⁴`).
-/

open Real Finset

namespace CertifiedGaps.HeisenbergLadder.Ray

/-! ### Secants and chords of a convex function -/

section Convex

variable {φ : ℝ → ℝ}

/-- The extended left secant is below `φ` to the right of `x₀`. -/
theorem secant_left_le (hφ : ConvexOn ℝ Set.univ φ) {xm x0 x hm l0 : ℝ} (hm0 : xm < x0)
    (hx : x0 ≤ x) (hl0 : l0 ≤ φ x0) (hhm : φ xm ≤ hm) :
    l0 + (l0 - hm) / (x0 - xm) * (x - x0) ≤ φ x := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using hl0
  have hs := hφ.slope_mono_adjacent (Set.mem_univ xm) (Set.mem_univ x) hm0 hx
  have h1 : (l0 - hm) / (x0 - xm) ≤ (φ x0 - φ xm) / (x0 - xm) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  have h2 : (φ x0 - φ xm) / (x0 - xm) * (x - x0) ≤ φ x - φ x0 := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)] at hs
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    linarith
  nlinarith

/-- The extended right secant is below `φ` to the left of `x₁`. -/
theorem secant_right_le (hφ : ConvexOn ℝ Set.univ φ) {x1 xp x l1 hp : ℝ} (h1p : x1 < xp)
    (hx : x ≤ x1) (hl1 : l1 ≤ φ x1) (hhp : φ xp ≤ hp) :
    l1 + (l1 - hp) / (xp - x1) * (x1 - x) ≤ φ x := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using hl1
  have hs := hφ.slope_mono_adjacent (Set.mem_univ x) (Set.mem_univ xp) hx h1p
  have h1 : (l1 - hp) / (xp - x1) ≤ (φ x1 - φ xp) / (xp - x1) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  have h2 : (φ x1 - φ xp) / (xp - x1) * (x1 - x) ≤ φ x - φ x1 := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)] at hs
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  nlinarith

/-- The chord is above `φ`. -/
theorem le_chord (hφ : ConvexOn ℝ Set.univ φ) {x0 x1 x : ℝ} (h01 : x0 < x1) (h0 : x0 ≤ x)
    (h1 : x ≤ x1) :
    φ x ≤ (x1 - x) / (x1 - x0) * φ x0 + (x - x0) / (x1 - x0) * φ x1 := by
  have hd : 0 < x1 - x0 := by linarith
  have := hφ.2 (Set.mem_univ x0) (Set.mem_univ x1) (div_nonneg (by linarith : (0:ℝ) ≤ x1 - x) hd.le)
    (div_nonneg (by linarith : (0:ℝ) ≤ x - x0) hd.le) (by field_simp; ring)
  simp only [smul_eq_mul] at this
  convert this using 2
  field_simp
  ring

end Convex

/-! ### The interval box over `ℚ` -/

/-- The grid data of one table entry: the four points and the enclosures of `φ` there. -/
structure BoxData where
  xm : ℚ
  x0 : ℚ
  x1 : ℚ
  xp : ℚ
  hm : ℚ
  l0 : ℚ
  h0 : ℚ
  l1 : ℚ
  h1 : ℚ
  hp : ℚ
  c : ℚ
  a0 : ℚ
  a1 : ℚ

namespace BoxData

variable (B : BoxData)

/-- The shift `c α(y)`. -/
def shift (y : ℚ) : ℚ := B.c * (B.a0 + B.a1 * y)

/-- The upper end of the box. -/
def upper : ℚ := max (B.h0 - B.shift B.x0) (B.h1 - B.shift B.x1)

/-- The left secant line. -/
def lineM (y : ℚ) : ℚ := B.l0 + (B.l0 - B.hm) / (B.x0 - B.xm) * (y - B.x0)

/-- The right secant line. -/
def lineP (y : ℚ) : ℚ := B.l1 + (B.l1 - B.hp) / (B.xp - B.x1) * (B.x1 - y)

/-- The combination `g_w`. -/
def comb (w y : ℚ) : ℚ := (1 - w) * B.lineM y + w * B.lineP y - B.shift y

/-- The lower bound from one weight. -/
def lowerW (w : ℚ) : ℚ := min (B.comb w B.x0) (B.comb w B.x1)

/-- The weight that makes `g_w` constant, clamped to `[0, 1]`. -/
def wStar : ℚ :=
  let s1 := (B.l0 - B.hm) / (B.x0 - B.xm) - B.c * B.a1
  let s2 := -((B.l1 - B.hp) / (B.xp - B.x1)) - B.c * B.a1
  max 0 (min 1 (s1 / (s1 - s2)))

/-- The lower end of the box. -/
def lower : ℚ := max (max (B.lowerW 0) (B.lowerW 1)) (B.lowerW B.wStar)

theorem wStar_mem : 0 ≤ B.wStar ∧ B.wStar ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The order of the grid. -/
def Ordered : Prop := B.xm < B.x0 ∧ B.x0 < B.x1 ∧ B.x1 < B.xp

instance : Decidable B.Ordered := by unfold Ordered; infer_instance

/-- An affine function on `[x₀, x₁]` is at least the smaller endpoint value. -/
theorem affine_ge_min {x0 x1 x p q : ℝ} (_h01 : x0 < x1) (h0 : x0 ≤ x) (h1 : x ≤ x1) :
    min (p + q * x0) (p + q * x1) ≤ p + q * x := by
  rcases le_total 0 q with hq | hq
  · exact (min_le_left _ _).trans (by nlinarith)
  · exact (min_le_right _ _).trans (by nlinarith)

/-- **The interval box.** For `φ` convex with the four enclosures, every `x ∈ [x₀, x₁]` has
`lower ≤ φ(x) - c α(x) ≤ upper`. -/
theorem sound (hB : B.Ordered) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (hmh : φ B.xm ≤ B.hm) (h0l : (B.l0 : ℝ) ≤ φ B.x0) (h0h : φ B.x0 ≤ B.h0)
    (h1l : (B.l1 : ℝ) ≤ φ B.x1) (h1h : φ B.x1 ≤ B.h1) (hph : φ B.xp ≤ B.hp)
    {x : ℝ} (hx0 : (B.x0 : ℝ) ≤ x) (hx1 : x ≤ B.x1) :
    (B.lower : ℝ) ≤ φ x - B.c * (B.a0 + B.a1 * x) ∧ φ x - B.c * (B.a0 + B.a1 * x) ≤ B.upper := by
  obtain ⟨hm0, h01, h1p⟩ := hB
  have hm0' : (B.xm : ℝ) < B.x0 := by exact_mod_cast hm0
  have h01' : (B.x0 : ℝ) < B.x1 := by exact_mod_cast h01
  have h1p' : (B.x1 : ℝ) < B.xp := by exact_mod_cast h1p
  constructor
  · -- the lower end: every admissible weight gives a lower bound
    have hw : ∀ w : ℚ, 0 ≤ w → w ≤ 1 → (B.lowerW w : ℝ) ≤ φ x - B.c * (B.a0 + B.a1 * x) := by
      intro w hw0 hw1
      have hw0' : (0 : ℝ) ≤ w := by exact_mod_cast hw0
      have hw1' : (w : ℝ) ≤ 1 := by exact_mod_cast hw1
      have sL := secant_left_le hφ hm0' hx0 h0l hmh
      have sR := secant_right_le hφ h1p' hx1 h1l hph
      -- g_w is affine: write it as p + q y
      set sl : ℝ := ((B.l0 : ℝ) - B.hm) / (B.x0 - B.xm)
      set sr : ℝ := ((B.l1 : ℝ) - B.hp) / (B.xp - B.x1)
      have hg : ∀ y : ℚ, (B.comb w y : ℝ) =
          ((1 - w) * (B.l0 - sl * B.x0) + w * (B.l1 + sr * B.x1) - B.c * B.a0) +
            ((1 - w) * sl - w * sr - B.c * B.a1) * y := by
        intro y
        simp only [comb, lineM, lineP, shift, sl, sr]
        push_cast
        ring
      have key := affine_ge_min (p := (1 - w) * (B.l0 - sl * B.x0) + w * (B.l1 + sr * B.x1) -
        B.c * B.a0) (q := (1 - w) * sl - w * sr - B.c * B.a1) h01' hx0 hx1
      simp only [lowerW]
      push_cast
      rw [hg, hg]
      refine key.trans ?_
      have : (1 - (w : ℝ)) * (B.l0 + sl * (x - B.x0)) + w * (B.l1 + sr * (B.x1 - x)) ≤ φ x := by
        nlinarith
      nlinarith
    have h0 := hw 0 le_rfl zero_le_one
    have h1 := hw 1 zero_le_one le_rfl
    have hs := hw B.wStar B.wStar_mem.1 B.wStar_mem.2
    simp only [lower]
    push_cast
    exact max_le (max_le h0 h1) hs
  · -- the upper end: the chord
    have hc := le_chord hφ h01' hx0 hx1
    have hd : (0 : ℝ) < B.x1 - B.x0 := by linarith
    set a : ℝ := (B.x1 - x) / (B.x1 - B.x0)
    set b : ℝ := (x - B.x0) / (B.x1 - B.x0)
    have ha : 0 ≤ a := div_nonneg (by linarith) hd.le
    have hb : 0 ≤ b := div_nonneg (by linarith) hd.le
    have hab : a + b = 1 := by simp only [a, b]; field_simp; ring
    have hxab : x = a * B.x0 + b * B.x1 := by simp only [a, b]; field_simp; ring
    clear_value a b
    have e : φ x - B.c * (B.a0 + B.a1 * x) ≤
        a * (φ B.x0 - B.c * (B.a0 + B.a1 * B.x0)) + b * (φ B.x1 - B.c * (B.a0 + B.a1 * B.x1)) := by
      have : B.c * (B.a0 + B.a1 * x) = a * (B.c * (B.a0 + B.a1 * B.x0)) +
          b * (B.c * (B.a0 + B.a1 * B.x1)) := by
        linear_combination (-(B.c * B.a0 : ℝ)) * hab + (B.c * B.a1 : ℝ) * hxab
      rw [this]; nlinarith
    have m0 : φ B.x0 - B.c * (B.a0 + B.a1 * B.x0) ≤ (B.upper : ℝ) := by
      simp only [upper, shift]; push_cast
      exact (by linarith : φ B.x0 - B.c * (B.a0 + B.a1 * B.x0) ≤ B.h0 - B.c * (B.a0 + B.a1 * B.x0)).trans
        (le_max_left _ _)
    have m1 : φ B.x1 - B.c * (B.a0 + B.a1 * B.x1) ≤ (B.upper : ℝ) := by
      simp only [upper, shift]; push_cast
      exact (by linarith : φ B.x1 - B.c * (B.a0 + B.a1 * B.x1) ≤ B.h1 - B.c * (B.a0 + B.a1 * B.x1)).trans
        (le_max_right _ _)
    calc _ ≤ _ := e
      _ ≤ a * B.upper + b * B.upper := by gcongr
      _ = B.upper := by rw [← add_mul, hab, one_mul]

end BoxData

/-! ### Rational bounds on `exp` -/

/-- The Taylor sum `∑_{m < N} y^m / m!` over `ℚ`, by recursion (fast in the kernel). -/
def taylorQ (y : ℚ) : ℕ → ℚ
  | 0 => 0
  | N + 1 => taylorQ y N + y ^ N / N.factorial

theorem taylorQ_eq (y : ℚ) (N : ℕ) : taylorQ y N = ∑ m ∈ range N, y ^ m / m.factorial := by
  induction N with
  | zero => rfl
  | succ N ih => rw [taylorQ, ih, sum_range_succ]

/-- Mathlib's remainder bound `|y|^N (N + 1) / (N! N)`. -/
def remQ (y : ℚ) (N : ℕ) : ℚ := |y| ^ N * ((N.succ : ℚ) / (N.factorial * N))

/-- The Taylor degree. -/
def expN : ℕ := 24

/-- Round down to a multiple of `2⁻⁸⁰`. -/
def floorD (q : ℚ) : ℚ := (⌊q * 2 ^ 80⌋ : ℚ) / 2 ^ 80

/-- Round up to a multiple of `2⁻⁸⁰`. -/
def ceilD (q : ℚ) : ℚ := (⌈q * 2 ^ 80⌉ : ℚ) / 2 ^ 80

theorem floorD_le (q : ℚ) : floorD q ≤ q := by
  rw [floorD, div_le_iff₀ (by positivity)]
  exact Int.floor_le _

theorem le_ceilD (q : ℚ) : q ≤ ceilD q := by
  rw [ceilD, le_div_iff₀ (by positivity)]
  exact Int.le_ceil _

/-- A lower bound on `exp q`, valid for `|q| ≤ 8`. -/
def expLo (q : ℚ) : ℚ :=
  let y := floorD q / 8
  (max 0 (taylorQ y expN - remQ y expN)) ^ 8

/-- An upper bound on `exp q`, valid for `|q| ≤ 8`. -/
def expHi (q : ℚ) : ℚ :=
  let y := ceilD q / 8
  (taylorQ y expN + remQ y expN) ^ 8

theorem taylor_bounds {y : ℚ} (hy : |y| ≤ 1) :
    ((taylorQ y expN - remQ y expN : ℚ) : ℝ) ≤ exp y ∧ exp y ≤ ((taylorQ y expN + remQ y expN : ℚ) : ℝ) := by
  have hy' : |(y : ℝ)| ≤ 1 := by exact_mod_cast hy
  have h := Real.exp_bound hy' (n := expN) (by decide)
  have e1 : ((taylorQ y expN : ℚ) : ℝ) = ∑ m ∈ range expN, (y : ℝ) ^ m / m.factorial := by
    simp [taylorQ_eq]
  have e2 : ((remQ y expN : ℚ) : ℝ) = |(y : ℝ)| ^ expN * (expN.succ / (expN.factorial * expN)) := by
    simp [remQ]
  rw [abs_sub_le_iff] at h
  push_cast
  rw [e1, e2]
  constructor <;> linarith [h.1, h.2]

theorem exp_eight (y : ℝ) : exp (8 * y) = exp y ^ 8 := by
  rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]

/-- `expLo` is a lower bound for `|q| ≤ 8`. -/
theorem expLo_le {q : ℚ} (hq : |floorD q| ≤ 8) : (expLo q : ℝ) ≤ exp q := by
  set y := floorD q / 8
  have hy : |y| ≤ 1 := by
    simp only [y, abs_div]; rw [div_le_one (by norm_num)]; simpa using hq
  have hb := (taylor_bounds hy).1
  have h1 : ((max 0 (taylorQ y expN - remQ y expN) : ℚ) : ℝ) ≤ exp y := by
    push_cast; exact max_le (exp_pos _).le (by exact_mod_cast hb)
  have h2 : exp (y : ℝ) ^ 8 = exp (floorD q) := by
    rw [← exp_eight]; congr 1; simp only [y]; push_cast; ring
  calc (expLo q : ℝ) = ((max 0 (taylorQ y expN - remQ y expN) : ℚ) : ℝ) ^ 8 := by
        simp [expLo, y]
    _ ≤ exp (y : ℝ) ^ 8 := pow_le_pow_left₀ (by positivity) h1 8
    _ = exp (floorD q) := h2
    _ ≤ exp q := exp_le_exp.2 (by exact_mod_cast floorD_le q)

/-- `expHi` is an upper bound for `|q| ≤ 8`. -/
theorem le_expHi {q : ℚ} (hq : |ceilD q| ≤ 8) : exp (q : ℝ) ≤ expHi q := by
  set y := ceilD q / 8
  have hy : |y| ≤ 1 := by
    simp only [y, abs_div]; rw [div_le_one (by norm_num)]; simpa using hq
  have hb := (taylor_bounds hy).2
  have h2 : exp (y : ℝ) ^ 8 = exp (ceilD q) := by
    rw [← exp_eight]; congr 1; simp only [y]; push_cast; ring
  calc exp (q : ℝ) ≤ exp (ceilD q) := exp_le_exp.2 (by exact_mod_cast le_ceilD q)
    _ = exp (y : ℝ) ^ 8 := h2.symm
    _ ≤ ((taylorQ y expN + remQ y expN : ℚ) : ℝ) ^ 8 :=
        pow_le_pow_left₀ (exp_pos _).le hb 8
    _ = expHi q := by simp [expHi, y]

end CertifiedGaps.HeisenbergLadder.Ray
