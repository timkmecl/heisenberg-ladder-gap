/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import LadderStage3.Column
import LadderStage3.Symm

/-!
# The trace table from integer totals

`hornerTotal n g = ∑_ρ ν_ρ ∑_w |z_ρ(w)|²` sums the integer columns over the representatives,
weighted by their orbit sizes. From its value `W` the shifted trace `e^{-11 a n} Z_n(11, g)` lies
between `thermalLower n W` and `thermalUpper n W` (`shiftedTrace_mem`), rational numbers with
the scale `Q = 2⁹²`, the Frobenius error `ℰ = 256 · 123634` and a Taylor enclosure of `e^x`,
`x = 11 (c - a n)`. `ladderTable_of_totals` turns totals whose enclosures lie inside the table
into `LadderTable`.
-/

open Matrix Finset
open scoped Nat

namespace CertifiedGaps.HeisenbergLadder.Stage3

open CertifiedGaps.Trace CertifiedGaps.Trace.EisensteinInt CertifiedGaps.Spectral

/-- **The integer total** `∑_ρ ν_ρ ∑_w |z_ρ(w)|²`. -/
def hornerTotal (n : ℕ) (g : Fin 3) : ℤ :=
  ∑ ρ ∈ univ.image (ladderRep (n := n)),
    (#{x | ladderRep x = ρ} : ℤ) * ∑ w, normSq (thermalColumn n g ρ w)

/-- The energy per rung `a = 1.15607` of the table. -/
def aRung : ℚ := 115607 / 100000

/-- `x_n = 11 (16 - α/8 - a n)`. -/
def thermalX (n : ℕ) : ℚ := 11 * (16 - (thermalDiag n : ℚ) / 8 - aRung * n)

/-- The Taylor sum `s_n = ∑_{j ≤ 200} x_n^j / j!`. -/
def taylorS (n : ℕ) : ℚ := ∑ j ∈ range 201, thermalX n ^ j / j !

/-- The Taylor remainder bound `t_n = x_n^200 / 200!`. -/
def taylorT (n : ℕ) : ℚ := thermalX n ^ 200 / 200 !

/-- The lower endpoint `s_n max(0, r - ℰ)² / Q²` with `r = ⌊√W⌋`. -/
def thermalLower (n W : ℕ) : ℚ :=
  taylorS n * max 0 ((Nat.sqrt W : ℚ) - frobeniusError) ^ 2 / thermalScale ^ 2

/-- The upper endpoint `(s_n + t_n)(r + 1 + ℰ)² / Q²`. -/
def thermalUpper (n W : ℕ) : ℚ :=
  (taylorS n + taylorT n) * ((Nat.sqrt W : ℚ) + 1 + frobeniusError) ^ 2 / thermalScale ^ 2

/-- `8 H` and `H` give the same half step: `e^{-(11/2)(H + c)} = e^{-(11/16)(8H + 8c)}`. -/
theorem gibbsHalf_hamC {n : ℕ} (hn : 2 ≤ n) (g : Fin 3) (c : ℝ) :
    gibbsHalf (hamC n g) 11 c = gibbsHalf ((ringE n g).map toComplex) (11 / 8) (8 * c) := by
  rw [gibbsHalf, gibbsHalf, ringE_map hn, hamC]
  congr 1
  push_cast
  module

/-- **The enclosure of one shifted trace from its integer total.** -/
theorem shiftedTrace_mem {n : ℕ} (hn : 2 ≤ n) (h8 : n ≤ 8) (g : Fin 3) {W : ℕ}
    (hx0 : 0 ≤ thermalX n) (hx : 2 * thermalX n ≤ 201) (hW : hornerTotal n g = W) :
    (thermalLower n W : ℝ) ≤ shiftedTrace 11 aRung n (gibbsTrace (hamC n g) 11) ∧
      shiftedTrace 11 aRung n (gibbsTrace (hamC n g) 11) ≤ thermalUpper n W := by
  set a : ℝ := (aRung : ℝ) * n with ha
  set c : ℝ := thermalShift n - a with hc
  have hH' : (hamC n g + (a : ℂ) • 1).IsHermitian :=
    (hamC_isHermitian n g).add (isHermitian_one.smul (Complex.conj_ofReal a))
  have hshift : shiftedTrace 11 aRung n (gibbsTrace (hamC n g) 11) =
      gibbsTrace (hamC n g + (a : ℂ) • 1) 11 := by
    rw [gibbsTrace_add_smul_one, shiftedTrace, ha, mul_assoc]
  have hhalf : gibbsHalf (hamC n g + (a : ℂ) • 1) 11 c = gibbsHalf (hamC n g) 11 (thermalShift n) := by
    rw [gibbsHalf_add_smul_one, hc, add_sub_cancel]
  have hxc : (11 : ℝ) * c = (thermalX n : ℝ) := by
    rw [hc, ha, thermalX, thermalShift]; push_cast; ring
  have hx0' : (0 : ℝ) ≤ thermalX n := by exact_mod_cast hx0
  have hx' : 2 * (thermalX n : ℝ) ≤ (200 : ℕ) + 1 := by
    have : ((2 * thermalX n : ℚ) : ℝ) ≤ ((201 : ℚ) : ℝ) := by exact_mod_cast hx
    push_cast at this ⊢; linarith
  obtain ⟨hs, ht⟩ := exp_mem_Icc_taylor hx0' hx'
  have hS : (taylorS n : ℝ) = ∑ j ∈ range (200 + 1), (thermalX n : ℝ) ^ j / j ! := by
    push_cast [taylorS]; rfl
  have hT : (taylorT n : ℝ) = (thermalX n : ℝ) ^ 200 / (200 ! : ℝ) := by
    push_cast [taylorT]; rfl
  have hQ : (0 : ℝ) < (thermalScale : ℝ) := by rw [thermalScale]; positivity
  have h := gibbsTrace_enclosure_of_rep hH' 11 c ladderRep
    (fun r ↦ by
      rw [hhalf, gibbsHalf_hamC hn]
      exact nsq_gibbsHalf_rep_of_norms (ladderGens n) (columnNorm_ladderGens hn g _ _)
        ladderRep exists_closure_ladderRep r)
    (fun ρ w ↦ toComplex (thermalColumn n g ρ w)) (Q := (thermalScale : ℝ))
    (E := columnError) (ℰ := frobeniusError) hQ (Nat.cast_nonneg _)
    (fun ρ _ ↦ by rw [hhalf]; exact thermalColumn_error hn h8 g ρ)
    (Nat.cast_nonneg _) ?_ (W := W) (r := Nat.sqrt W) ?_ (by exact_mod_cast Nat.sqrt_le' W)
    (by exact_mod_cast Nat.lt_succ_sqrt' W) (s := (taylorS n : ℝ)) (t := (taylorT n : ℝ))
    (by rw [hxc, hS]; exact hs) (by rw [hxc, hS, hT]; exact ht)
  · rw [hshift]
    have hL : (thermalLower n W : ℝ) = (taylorS n : ℝ) *
        max 0 ((Nat.sqrt W : ℝ) - (frobeniusError : ℝ)) ^ 2 / (thermalScale : ℝ) ^ 2 := by
      push_cast [thermalLower]; rfl
    have hU : (thermalUpper n W : ℝ) = ((taylorS n : ℝ) + (taylorT n : ℝ)) *
        ((Nat.sqrt W : ℝ) + 1 + (frobeniusError : ℝ)) ^ 2 / (thermalScale : ℝ) ^ 2 := by
      push_cast [thermalUpper]; rfl
    rw [hL, hU]
    exact h
  · rw [frobeniusError, Nat.cast_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_states_le h8) (sq_nonneg _)
  · simp_rw [nsq_eq_sum, norm_toComplex_sq]
    have := congrArg (Int.cast : ℤ → ℝ) hW
    rw [hornerTotal] at this
    push_cast at this ⊢
    exact this

/-- The totals reproduce given values at the nine points. -/
def LadderTotals (W : ℕ → Fin 3 → ℕ) : Prop :=
  ∀ n ∈ [4, 6, 8], ∀ g : Fin 3, hornerTotal n g = W n g

/-- The rational check: the enclosures of the totals lie strictly inside the table. -/
def TotalsInside (W : ℕ → Fin 3 → ℕ) : Prop :=
  ∀ n ∈ [4, 6, 8], ∀ g : Fin 3, 0 ≤ thermalX n ∧ 2 * thermalX n ≤ 201 ∧
    (Magic.tableAt Magic.tableLoRows g n).getD 0 < thermalLower n (W n g) ∧
    thermalUpper n (W n g) < (Magic.tableAt Magic.tableHiRows g n).getD 0

/-- The traces of the table are those of `hamC`. -/
theorem ladderTraces_eq (g : Fin 3) (n : ℕ) :
    Magic.ladderTraces g n 11 = gibbsTrace (hamC n g) 11 := by
  fin_cases g <;> rfl

/-- **The trace table from integer totals.** If the integer totals take the values `W` and their
rational enclosures lie inside the table, then `LadderTable` holds. -/
theorem ladderTable_of_totals {W : ℕ → Fin 3 → ℕ} (hW : LadderTotals W) (hin : TotalsInside W) :
    Magic.LadderTable := by
  intro n hn g b
  have hn' : n ∈ [4, 6, 8] := hn
  have h28 : 2 ≤ n ∧ n ≤ 8 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn'
    rcases hn' with rfl | rfl | rfl <;> omega
  obtain ⟨hx0, hx, hlo, hhi⟩ := hin n hn' g
  obtain ⟨l, u⟩ := shiftedTrace_mem h28.1 h28.2 g hx0 hx (hW n hn' g)
  have hlo' := (Rat.cast_lt (K := ℝ)).2 hlo
  have hhi' := (Rat.cast_lt (K := ℝ)).2 hhi
  have ha : ((aRung : ℚ) : ℝ) = 115607 / 100000 := by norm_num [aRung]
  rw [ha] at l u
  change (Magic.ladderTable.lo g n = some b → (b : ℝ) < shiftedTrace 11 (115607 / 100000) n
      (Magic.ladderTraces g n 11)) ∧ (Magic.ladderTable.hi g n = some b →
      shiftedTrace 11 (115607 / 100000) n (Magic.ladderTraces g n 11) < b)
  rw [ladderTraces_eq]
  constructor
  · intro hb
    have : (Magic.tableAt Magic.tableLoRows g n).getD 0 = b := by
      rw [show Magic.ladderTable.lo g n = Magic.tableAt Magic.tableLoRows g n from rfl] at hb
      rw [hb]; rfl
    rw [this] at hlo'
    linarith
  · intro hb
    have : (Magic.tableAt Magic.tableHiRows g n).getD 0 = b := by
      rw [show Magic.ladderTable.hi g n = Magic.tableAt Magic.tableHiRows g n from rfl] at hb
      rw [hb]; rfl
    rw [this] at hhi'
    linarith

end CertifiedGaps.HeisenbergLadder.Stage3
