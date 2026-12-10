/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import LadderStage3.Band
import LadderStage3.Table

/-!
# The packed evaluator of the ladder totals

The matrix `B = α I - 8 H_n(g)` over `ℤ[ω]` has the coordinates `B = A + Vω` with
`A = α I - ∑ⱼ (tabU)_{j,j+1}`, `V = -∑ⱼ (tabV)_{j,j+1}` (`thermalMatrix_u`, `thermalMatrix_v`).
For the twists `1` and `P`, `V = 0` and the columns are column recursions of the banded matrix
`bandU n g` (`thermalColumn_eq_int`); for `C` they are those of the real form
`[[A, -V], [V, A - V]]`, the block band `bandC n` on `2 · 4ⁿ` rows (`thermalColumn_eq_C`). The
packed totals (`packedTotalL`) are then the integer totals (`hornerTotal_eq_of_packed`).
-/

open Matrix Finset
open scoped Nat

namespace CertifiedGaps.HeisenbergLadder.Stage3

open CertifiedGaps.Trace CertifiedGaps.Trace.EisensteinInt CertifiedGaps.Trace.Packed
  CertifiedGaps.SpinOneHeisenberg CertifiedGaps.SpinOneHeisenberg.ThermalPacked

/-! ### The integer tables -/

/-- The coordinate `u` of the bond. -/
def tabU (g : Fin 3) : Matrix (Rung × Rung) (Rung × Rung) ℤ := fun p q ↦ (bondE (twistPhase g) p q).u

/-- The coordinate `v` of the bond. -/
def tabV (g : Fin 3) : Matrix (Rung × Rung) (Rung × Rung) ℤ := fun p q ↦ (bondE (twistPhase g) p q).v

theorem tabV_zero_one' : ∀ p q : Rung × Rung,
    (bondE (twistPhase 0) p q).v = 0 ∧ (bondE (twistPhase 1) p q).v = 0 := by decide +kernel

theorem tabV_zero_one (p q : Rung × Rung) : tabV 0 p q = 0 ∧ tabV 1 p q = 0 := tabV_zero_one' p q

theorem tabV_two_diag' : ∀ p : Rung × Rung, (bondE (twistPhase 2) p p).v = 0 := by decide +kernel

theorem tabV_two_diag (p : Rung × Rung) : tabV 2 p p = 0 := tabV_two_diag' p

/-- Entries of a twisted ring over `ℤ` are linear in the tables. -/
theorem twistedRingZ_apply {n : ℕ} (T Tc : Matrix (Rung × Rung) (Rung × Rung) ℤ) (σ τ : Fin n → Rung) :
    twistedRingHamiltonian T Tc n σ τ = ∑ j : Fin n, if (∀ i, i ≠ j → i ≠ finRotate n j → σ i = τ i)
      then (if (j : ℕ) + 1 = n then Tc else T) (σ j, σ (finRotate n j)) (τ j, τ (finRotate n j))
      else 0 := by
  simp only [twistedRingHamiltonian, Matrix.sum_apply, bondOp, of_apply]

theorem twistedRingZ_sub {n : ℕ} (A Ac C Cc : Matrix (Rung × Rung) (Rung × Rung) ℤ) (σ τ : Fin n → Rung) :
    twistedRingHamiltonian (A - C) (Ac - Cc) n σ τ =
      twistedRingHamiltonian A Ac n σ τ - twistedRingHamiltonian C Cc n σ τ := by
  simp only [twistedRingZ_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

theorem twistedRingZ_neg {n : ℕ} (A Ac : Matrix (Rung × Rung) (Rung × Rung) ℤ) (σ τ : Fin n → Rung) :
    twistedRingHamiltonian (-A) (-Ac) n σ τ = -twistedRingHamiltonian A Ac n σ τ := by
  simp only [twistedRingZ_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

theorem twistedRingZ_zero {n : ℕ} (σ τ : Fin n → Rung) :
    twistedRingHamiltonian (0 : Matrix (Rung × Rung) (Rung × Rung) ℤ) 0 n σ τ = 0 := by
  simp only [twistedRingZ_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs <;> simp

/-- The coordinate `u` of `B`. -/
theorem thermalMatrix_u (n : ℕ) (g : Fin 3) (σ τ : Fin n → Rung) :
    (thermalMatrix n g σ τ).u =
      (if σ = τ then thermalDiag n else 0) - twistedRingHamiltonian (tabU 0) (tabU g) n σ τ := by
  have h := congrFun (congrFun (twistedRingHamiltonian_map (bondE 1) (bondE (twistPhase g)) n uHom) σ) τ
  simp only [Matrix.map_apply] at h
  rw [thermalMatrix, Matrix.sub_apply, sub_u, ringE,
    show (twistedRingHamiltonian (bondE 1) (bondE (twistPhase g)) n σ τ).u =
      uHom (twistedRingHamiltonian (bondE 1) (bondE (twistPhase g)) n σ τ) from rfl, h,
    Matrix.smul_apply, one_apply]
  congr 1
  split_ifs <;> simp

/-- The coordinate `v` of `B`. -/
theorem thermalMatrix_v (n : ℕ) (g : Fin 3) (σ τ : Fin n → Rung) :
    (thermalMatrix n g σ τ).v = -twistedRingHamiltonian (tabV 0) (tabV g) n σ τ := by
  have h := congrFun (congrFun (twistedRingHamiltonian_map (bondE 1) (bondE (twistPhase g)) n vHom) σ) τ
  simp only [Matrix.map_apply] at h
  rw [thermalMatrix, Matrix.sub_apply, sub_v, ringE,
    show (twistedRingHamiltonian (bondE 1) (bondE (twistPhase g)) n σ τ).v =
      vHom (twistedRingHamiltonian (bondE 1) (bondE (twistPhase g)) n σ τ) from rfl, h,
    Matrix.smul_apply, one_apply]
  have h0 : ((if σ = τ then (1 : EisensteinInt) else 0) • (thermalDiag n : EisensteinInt)).v = 0 := by
    split_ifs <;> simp
  rw [smul_eq_mul] at h0 ⊢
  rw [mul_comm] at h0
  rw [h0, zero_sub]
  rfl

/-! ### The bands stay in range -/

theorem stateNum_updΔ {n : ℕ} {j k : Fin n} (hjk : j ≠ k) {Δ : ℤ × ℤ} (σ : Fin n → Rung)
    (hok : OkΔ (code (σ j)) (code (σ k)) Δ) :
    ((stateNum n (updΔ j k Δ σ) : ℕ) : ℤ) = stateNum n σ + offZ j k Δ := by
  obtain ⟨h1, h2, h3, h4⟩ := hok
  rw [updΔ, stateNum_update₂ σ hjk, code_codeR h1 h2, code_codeR h3 h4, offZ]
  ring

theorem bondHop_inRange {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (T : Matrix (Rung × Rung) (Rung × Rung) ℤ)
    (Δ : ℤ × ℤ) (neg : Bool) {x : ℕ} (hx : x < 4 ^ n)
    (hm : (bondHop n j k T Δ neg).mask.getD x 0 ≠ 0) :
    ((bondHop n j k T Δ neg).up = true → x + (bondHop n j k T Δ neg).off < 4 ^ n) ∧
      ((bondHop n j k T Δ neg).up = false → (bondHop n j k T Δ neg).off ≤ x) := by
  set σ := (stateNum n).symm ⟨x, hx⟩ with hσdef
  have hσ : (stateNum n σ : ℕ) = x := by simp [σ]
  rw [bondHop, getD_map_range _ _ _ _ hx, ← hσ, dig_stateNum, dig_stateNum] at hm
  have hok : OkΔ (code (σ j)) (code (σ k)) Δ := by
    by_contra h
    apply hm
    simp [entryΔ, h]
  have he := stateNum_updΔ hjk σ hok
  have hlt := (stateNum n (updΔ j k Δ σ)).isLt
  rw [hσ] at he
  generalize (stateNum n (updΔ j k Δ σ) : ℕ) = A at he hlt
  generalize 4 ^ n = N at hlt ⊢
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · simp only [bondHop, decide_eq_true_eq] at hu ⊢
    have hn' : ((offZ j k Δ).natAbs : ℤ) = offZ j k Δ := Int.natAbs_of_nonneg hu.le
    omega
  · simp only [bondHop, decide_eq_false_iff_not, not_lt] at hu ⊢
    have hn' : ((offZ j k Δ).natAbs : ℤ) = -offZ j k Δ := by
      rw [Int.natCast_natAbs, abs_of_nonpos hu]
    omega

/-- **The ring bands stay in range.** -/
theorem ringBandT_inRange {n : ℕ} (hn : 2 ≤ n) (α : ℤ) (T Tc : Matrix (Rung × Rung) (Rung × Rung) ℤ) :
    (ringBandT n α T Tc).InRange (4 ^ n) := by
  intro h hh x hx hm
  have hh' : ∃ j < n, ∃ Δ ∈ deltas, ∃ neg : Bool, h = bondHop n j (succOf n j) (tabOf n j T Tc) Δ neg := by
    simp only [ringBandT, List.mem_append, List.mem_filter, List.mem_flatMap, List.mem_range,
      List.mem_map] at hh
    rcases hh with ⟨⟨j, hj, Δ, hΔ, rfl⟩, -⟩ | ⟨⟨j, hj, Δ, hΔ, rfl⟩, -⟩
    · exact ⟨j, hj, Δ, hΔ, true, rfl⟩
    · exact ⟨j, hj, Δ, hΔ, false, rfl⟩
  obtain ⟨j, hj, Δ, -, neg, rfl⟩ := hh'
  have hs := succOf_val (n := n) ⟨j, hj⟩
  simp only at hs
  rw [hs] at hm ⊢
  exact bondHop_inRange (j := ⟨j, hj⟩) (ne_finRotate hn _) _ Δ neg hx hm

/-! ### The coefficients and the parameters -/

/-- The numerators `v_j = 88ʲ 240!/j!` of the conditioned Poisson weights. -/
def poissonNumL (j : ℕ) : ℕ := 88 ^ j * (240 ! / j !)

/-- `∑_{j ≤ 240} v_j`. -/
def poissonDenL : ℕ := ((List.range 241).map poissonNumL).sum

/-- The coefficient `q_j = ⌊2⁹² v_j / ∑ v⌋` in natural-number arithmetic. -/
def coeffNatL (j : ℕ) : ℕ := 2 ^ 92 * poissonNumL j / poissonDenL

/-- The coefficients `q_0, …, q_209`; the later ones vanish. -/
def ladderCoeffs : List ℕ := (List.range 210).map coeffNatL

theorem poissonWeight_eqL {j : ℕ} (hj : j ≤ 240) :
    poissonWeight 88 240 j = (poissonNumL j : ℚ) / poissonDenL := by
  have hcast : ∀ l ≤ 240, (poissonNumL l : ℚ) = 88 ^ l / l ! * 240 ! := fun l hl ↦ by
    rw [poissonNumL, Nat.cast_mul, Nat.cast_div (Nat.factorial_dvd_factorial hl)
      (by positivity)]
    push_cast
    ring
  have hden : (poissonDenL : ℚ) = poissonMass 88 240 * 240 ! := by
    rw [poissonDenL, list_sum_range, Nat.cast_sum, poissonMass, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l hl ↦ hcast l (by simp at hl; omega)
  have h240 : (240 ! : ℚ) ≠ 0 := by positivity
  rw [poissonWeight, hcast j hj, hden, mul_div_mul_right _ _ h240]

theorem thermalCoeff_eqL {j : ℕ} (hj : j ≤ 240) : thermalCoeff j = coeffNatL j := by
  rw [thermalCoeff, poissonWeight_eqL hj, thermalScale, ← mul_div_assoc,
    show (2 : ℚ) ^ 92 * poissonNumL j = ((2 ^ 92 * poissonNumL j : ℕ) : ℚ) by push_cast; rfl,
    Rat.floor_natCast_div_natCast, coeffNatL]
  push_cast
  rfl

set_option maxRecDepth 10000 in
theorem coeffNatL_tail : ∀ j ∈ List.range' 210 31, coeffNatL j = 0 := by decide +kernel

theorem coeff_listL :
    (List.range (240 + 1)).map thermalCoeff = ladderCoeffs.map (↑) ++ List.replicate 31 (0 : ℤ) := by
  refine List.ext_getElem (by simp [ladderCoeffs]) fun j h1 h2 ↦ ?_
  have hj : j < 241 := by simpa using h1
  rw [List.getElem_map, List.getElem_range, List.getElem_append]
  split_ifs with h210
  · simp [ladderCoeffs, thermalCoeff_eqL (by omega : j ≤ 240)]
  · have h210' : 210 ≤ j := by simpa [ladderCoeffs] using h210
    rw [List.getElem_replicate, thermalCoeff_eqL (by omega),
      coeffNatL_tail j (List.mem_range'_1.2 ⟨h210', by omega⟩)]
    rfl

/-- The packing parameters: lanes of `104` bits, bias `2⁹⁴`, scale `128` (`⌊u/128⌋ = u >>> 7`). -/
def ladderParams : Params := ⟨104, 94, 128, 7, 1⟩

theorem ladderParams_ok : ladderParams.Ok := by decide +kernel

set_option maxRecDepth 10000 in
theorem ladderCoeffs_le : ∀ t ∈ ladderCoeffs, t ≤ ladderParams.B := by decide +kernel

/-! ### The twists `1` and `P` -/

/-- The banded matrix of `B = α I - 8 H_n(g)` for the twists `1`, `P` (and its `u` part for `C`). -/
def bandU (n : ℕ) (g : Fin 3) : Band := ringBandT n (thermalDiag n) (tabU 0) (tabU g)

theorem tabV_eq_zero {g : Fin 3} (hg : g ≠ 2) : tabV g = 0 := by
  ext p q
  fin_cases g
  · exact (tabV_zero_one p q).1
  · exact (tabV_zero_one p q).2
  · exact absurd rfl hg

theorem thermalMatrix_eq_band {n : ℕ} (hn : 2 ≤ n) {g : Fin 3} (hg : g ≠ 2) :
    thermalMatrix n g =
      (((bandU n g).matrix (4 ^ n)).submatrix (stateNum n) (stateNum n)).map (↑) := by
  ext σ τ
  · rw [thermalMatrix_u, Matrix.map_apply, submatrix_apply, bandU, ringBandT_entry hn]
    simp only [intCast_u]
  · rw [thermalMatrix_v, tabV_eq_zero (Fin.ne_of_val_ne (by decide)), tabV_eq_zero hg,
      twistedRingZ_zero, Matrix.map_apply]
    simp

/-- **The columns of the twists `1` and `P` are column recursions of `bandU`.** -/
theorem thermalColumn_eq_int {n : ℕ} (hn : 2 ≤ n) {g : Fin 3} (hg : g ≠ 2)
    (hD : (bandU n g).InRange (4 ^ n)) (ρ w : Fin n → Rung) :
    thermalColumn n g ρ w = ((specCol (bandU n g) 128 (stateNum n ρ) (ladderCoeffs.map (↑))
      (stateNum n w) : ℤ) : EisensteinInt) := by
  rw [thermalColumn, thermalMatrix_eq_band hn hg, hornerFloorE_map_intCast]
  beta_reduce
  rw [hornerFloor_submatrix, hornerFloor_eq_specCol hD, coeff_listL, specCol_append_zeros]

/-! ### The twist `C` -/

/-- The four blocks of the real form `[[A, -V], [V, A - V]]` of `B` for the twist `C`. -/
def bandUV (n : ℕ) : Band := ringBandT n 0 (-tabV 0) (-tabV 2)
def bandVU (n : ℕ) : Band := ringBandT n 0 (tabV 0) (tabV 2)
def bandVV (n : ℕ) : Band := ringBandT n (thermalDiag n) (tabU 0 - tabV 0) (tabU 2 - tabV 2)

/-- **The block band of the twist `C`** on `2 · 4ⁿ` rows. -/
def bandC (n : ℕ) : Band := realBand (4 ^ n) (bandU n 2) (bandUV n) (bandVU n) (bandVV n)

/-- The numbering of the coordinates: `u` of `σ` is row `stateNum σ`, `v` is row
`4ⁿ + stateNum σ`. -/
def coordL (n : ℕ) : (Fin n → Rung) ⊕ (Fin n → Rung) ≃ Fin (4 ^ n + 4 ^ n) :=
  (Equiv.sumCongr (stateNum n) (stateNum n)).trans finSumFinEquiv

theorem coordL_inl {n : ℕ} (σ : Fin n → Rung) :
    coordL n (Sum.inl σ) = ⟨blk (4 ^ n) false (stateNum n σ), blk_lt false (stateNum n σ).isLt⟩ :=
  Fin.ext (by simp [coordL, blk])

theorem coordL_inr {n : ℕ} (σ : Fin n → Rung) :
    coordL n (Sum.inr σ) = ⟨blk (4 ^ n) true (stateNum n σ), blk_lt true (stateNum n σ).isLt⟩ :=
  Fin.ext (by simp [coordL, blk, add_comm])

/-- A ring band whose tables vanish on the diagonal has zero diagonal. -/
theorem ringBandT_diag_zero (n : ℕ) {T Tc : Matrix (Rung × Rung) (Rung × Rung) ℤ}
    (hT : ∀ p, T p p = 0) (hTc : ∀ p, Tc p p = 0) (k : ℕ) :
    (ringBandT n 0 T Tc).pos.getD k 0 = (ringBandT n 0 T Tc).neg.getD k 0 := by
  have hd : ∀ x, ringDiagT n 0 T Tc x = 0 := fun x ↦ by
    rw [ringDiagT, zero_sub, neg_eq_zero]
    refine List.sum_eq_zero fun v hv ↦ ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hv
    rw [tabN]
    split_ifs
    · rw [tabOf]; split_ifs
      · exact hTc _
      · exact hT _
    · rfl
  by_cases hk : k < 4 ^ n
  · simp [ringBandT, hd]
  · simp only [ringBandT, List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getElem?_eq_none (by simp; omega)]
    simp

theorem tabV_zero_diag (p : Rung × Rung) : tabV 0 p p = 0 := (tabV_zero_one p p).1

/-- **The real form of `B` for `C` is the block band**, relabelled by the coordinates. -/
theorem realify_thermalMatrix_two {n : ℕ} (hn : 2 ≤ n) :
    realify (thermalMatrix n 2) =
      ((bandC n).matrix (4 ^ n + 4 ^ n)).submatrix (coordL n) (coordL n) := by
  have hr := fun α T Tc ↦ ringBandT_inRange (n := n) hn α T Tc
  have hentry := realBand_entry (hr (thermalDiag n) (tabU 0) (tabU 2)) (hr 0 (-tabV 0) (-tabV 2))
    (hr 0 (tabV 0) (tabV 2)) (hr (thermalDiag n) (tabU 0 - tabV 0) (tabU 2 - tabV 2))
    (ringBandT_diag_zero n (fun p ↦ by simp [tabV_zero_diag]) (fun p ↦ by simp [tabV_two_diag]))
    (ringBandT_diag_zero n tabV_zero_diag tabV_two_diag)
  ext (σ | σ) (τ | τ) <;>
    simp only [realify, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.submatrix_apply, coordL_inl,
      coordL_inr, Matrix.map_apply, Matrix.neg_apply, Matrix.sub_apply, uHom_apply, vHom_apply,
      bandC, bandU, bandUV, bandVU, bandVV] <;>
    rw [hentry] <;>
    simp only [pickBlock, ite_true, ite_false, Bool.false_eq_true] <;>
    rw [ringBandT_entry hn]
  · rw [thermalMatrix_u]
  · rw [thermalMatrix_v, twistedRingZ_neg]
    simp
  · rw [thermalMatrix_v]
    simp
  · rw [thermalMatrix_u, thermalMatrix_v, twistedRingZ_sub]
    ring

/-- **The columns of the twist `C`**: the coordinates `u, v` of `z_ρ(w)` are rows
`stateNum w` and `4ⁿ + stateNum w` of the column recursion of `bandC`. -/
theorem thermalColumn_eq_C {n : ℕ} (hn : 2 ≤ n) (hD : (bandC n).InRange (4 ^ n + 4 ^ n))
    (ρ w : Fin n → Rung) :
    thermalColumn n 2 ρ w =
      ⟨specCol (bandC n) 128 (stateNum n ρ) (ladderCoeffs.map (↑)) (stateNum n w),
        specCol (bandC n) 128 (stateNum n ρ) (ladderCoeffs.map (↑)) (4 ^ n + stateNum n w)⟩ := by
  rw [thermalColumn, hornerFloorE_realify, realify_thermalMatrix_two hn, hornerFloor_submatrix,
    hornerFloor_submatrix, hornerFloor_eq_specCol hD, hornerFloor_eq_specCol hD, coeff_listL,
    specCol_append_zeros, coordL_inl, coordL_inr, coordL_inl]
  rfl

/-! ### The totals -/

/-- The representative on numbers. -/
def repNum (n x : ℕ) : ℕ :=
  if h : x < 4 ^ n then (stateNum n (ladderRep ((stateNum n).symm ⟨x, h⟩)) : ℕ) else 0

theorem repNum_stateNum {n : ℕ} (σ : Fin n → Rung) :
    repNum n (stateNum n σ) = stateNum n (ladderRep σ) := by
  simp [repNum]

theorem repNum_lt {n x : ℕ} (hx : x < 4 ^ n) : repNum n x < 4 ^ n := by
  rw [repNum, dif_pos hx]; exact Fin.isLt _

theorem hornerTotal_eq_sum_rep (n : ℕ) (g : Fin 3) :
    hornerTotal n g = ∑ x : Fin n → Rung, ∑ w, normSq (thermalColumn n g (ladderRep x) w) := by
  have h := Finset.sum_comp (s := univ) (fun ρ ↦ ∑ w, normSq (thermalColumn n g ρ w))
    (ladderRep (n := n))
  simp only [nsmul_eq_mul] at h
  rw [h, hornerTotal]

/-- **The packed totals** of the three twists. -/
def packedTotalL (n : ℕ) : Fin 3 → Option ℤ :=
  ![(packedTotal ladderParams (bandU n 0) (repNum n) (4 ^ n) ladderCoeffs).map (↑),
    (packedTotal ladderParams (bandU n 1) (repNum n) (4 ^ n) ladderCoeffs).map (↑),
    packedTotalE ladderParams (bandC n) (repNum n) (4 ^ n) ladderCoeffs]

theorem hornerTotal_eq_of_packed_int {n : ℕ} (hn : 2 ≤ n) {g : Fin 3} (hg : g ≠ 2) {W : ℕ}
    (h : packedTotal ladderParams (bandU n g) (repNum n) (4 ^ n) ladderCoeffs = some W) :
    hornerTotal n g = W := by
  obtain ⟨hD, hW⟩ := packedTotal_spec ladderParams_ok ladderCoeffs_le (fun _ hx ↦ repNum_lt hx) h
  rw [hornerTotal_eq_sum_rep, hW, ← sum_states (fun x ↦ ∑ k ∈ range (4 ^ n),
    specCol (bandU n g) ladderParams.s (repNum n x) (ladderCoeffs.map (↑)) k ^ 2)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [repNum_stateNum, ← sum_states (fun k ↦ specCol (bandU n g) ladderParams.s
    (stateNum n (ladderRep x)) (ladderCoeffs.map (↑)) k ^ 2)]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [thermalColumn_eq_int hn hg hD, normSq_intCast]; rfl

theorem hornerTotal_eq_of_packed_C {n : ℕ} (hn : 2 ≤ n) {W : ℤ}
    (h : packedTotalE ladderParams (bandC n) (repNum n) (4 ^ n) ladderCoeffs = some W) :
    hornerTotal n 2 = W := by
  obtain ⟨hD, hW⟩ := packedTotalE_spec ladderParams_ok ladderCoeffs_le (fun _ hx ↦ repNum_lt hx) h
  rw [hornerTotal_eq_sum_rep, hW, ← sum_states (fun x ↦ ∑ k ∈ range (4 ^ n),
    normSqZ (specCol (bandC n) ladderParams.s (repNum n x) (ladderCoeffs.map (↑)) k)
      (specCol (bandC n) ladderParams.s (repNum n x) (ladderCoeffs.map (↑)) (4 ^ n + k)))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [repNum_stateNum, ← sum_states (fun k ↦ normSqZ (specCol (bandC n) ladderParams.s
    (stateNum n (ladderRep x)) (ladderCoeffs.map (↑)) k) (specCol (bandC n) ladderParams.s
      (stateNum n (ladderRep x)) (ladderCoeffs.map (↑)) (4 ^ n + k)))]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [thermalColumn_eq_C hn hD]; rfl

/-- **The packed total is the integer total**, for every twist. -/
theorem hornerTotal_eq_of_packed {n : ℕ} (hn : 2 ≤ n) {g : Fin 3} {W : ℤ}
    (h : packedTotalL n g = some W) : hornerTotal n g = W := by
  fin_cases g
  · obtain ⟨W', h', rfl⟩ := Option.map_eq_some_iff.1 h
    exact hornerTotal_eq_of_packed_int hn (g := 0) (by decide) h'
  · obtain ⟨W', h', rfl⟩ := Option.map_eq_some_iff.1 h
    exact hornerTotal_eq_of_packed_int hn (g := 1) (by decide) h'
  · exact hornerTotal_eq_of_packed_C hn h

/-- **`LadderTotals` from the packed evaluator.** -/
theorem ladderTotals_of_packed {W : ℕ → Fin 3 → ℕ}
    (h : ∀ n ∈ [4, 6, 8], ∀ g, packedTotalL n g = some (W n g)) : LadderTotals W := by
  intro n hn g
  have hn' : 2 ≤ n := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl <;> norm_num
  exact hornerTotal_eq_of_packed hn' (h n hn g)

end CertifiedGaps.HeisenbergLadder.Stage3
