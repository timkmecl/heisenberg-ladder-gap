/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import CertifiedGaps.Models.HeisenbergLadderSectors
import CertifiedGaps.Heisenberg.SectorTransferC

/-!
# Twisted two-leg ladders

The physical ladder twisted by a real `3 × 3` matrix `R` on its closing bond,

  `H_L(R) = ∑_{j < L-1} ∑_a S_{a,j} · S_{a,j+1} + ∑_a ∑_{αβ} R_{αβ} S^α_{a,L-1} S^β_{a,0}
           + J⊥ ∑_j S_{1,j} · S_{2,j}`

(`physicalTwisted`), for `R = 1`, the `π` rotation `pRot` about `z`, and the `2π/3` rotation
`cRot` about `z` (or its inverse). In the magic basis the closing bond becomes
`-∑_a ∑_{αβ} R_{αβ} X_{a,α} ⊗ X_{a,β}` (`magicRotBond`). A real orthogonal change `Q` of the rung
basis with `Q X_{a,α} Qᵀ = ∑_β c_{αβ} X_{a,β}` turns the twist `R` into `cᵀ R c`
(`conj_magicRotBond`): the triplet of a rung transforms as a vector. With Lu's rotation `cBasis`
(`cBasisᵀ cRot cBasis = permRot (x → y → z)`) this identifies the `C`-twisted ladder with the
cyclically relabeled ring of the generic `A₄` theorem; the `P`-twisted ladder is directly the
sign-twisted ring.

## Main results

* `physicalTwistedZ_pRot`: `Z_L(β, P) = SingleSite.partitionFunction … (ladderA4 J).sz`.
* `physicalTwistedZ_cRot`, `physicalTwistedZ_cRot_transpose`:
  `Z_L(β, C) = Z_L(β, C⁻¹) = twistPartitionFunction … labelCycle`.
-/

open Matrix
open scoped Kronecker

namespace CertifiedGaps.HeisenbergLadder.Magic

open SingleSite SpinHalf SpinOneHeisenberg SpinOne

/-! ### Definitions -/

/-- The leg exchange of a rung pair with the second rung rotated by `R`:
`∑_a ∑_{αβ} R_{αβ} S^α_a ⊗ S^β_a`. -/
noncomputable def legRotExchange (R : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  ∑ a : Fin 2, ∑ α, ∑ β, (R α β : ℂ) • (legS (a, α) ⊗ₖ legS (a, β))

/-- The rung exchange `J⊥ S_1 · S_2`. -/
noncomputable def rungExchangeC (Jperp : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (Jperp : ℂ) • ∑ k, spinHalf k ⊗ₖ spinHalf k

/-- **The physical ladder twisted by `R`** on its closing bond `L - 1 → 0`. -/
noncomputable def physicalTwisted (Jperp : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (L : ℕ) :
    Matrix (Fin L → Fin 2 × Fin 2) (Fin L → Fin 2 × Fin 2) ℂ :=
  twistedRingHamiltonian (legRotExchange 1) (legRotExchange R) L + siteSum (rungExchangeC Jperp) L

/-- The twisted partition function `Z_L(β, R) = Re Tr e^{-β H_L(R)}`. -/
noncomputable def physicalTwistedZ (Jperp : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (L : ℕ) (β : ℝ) :
    ℝ :=
  gibbsTrace (physicalTwisted Jperp R L) β

/-- The `π` rotation about `z`. -/
def pRot : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 0, 0; 0, -1, 0; 0, 0, 1]

/-- The bond factors as complex matrices. -/
noncomputable def Xc (α : Fin 2 × Fin 3) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (X α).map (↑)

/-- The magic bond twisted by `R`: `-∑_a ∑_{αβ} R_{αβ} X_{a,α} ⊗ X_{a,β}`. -/
noncomputable def magicRotBond (R : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  -∑ a : Fin 2, ∑ α, ∑ β, (R α β : ℂ) • (Xc (a, α) ⊗ₖ Xc (a, β))

/-! ### From the physical basis to the magic basis -/

/-- `V† S_{a,α} V = i X_{a,α}`. -/
theorem Vh_legS_V (α : Fin 2 × Fin 3) : Vᴴ * legS α * V = Complex.I • Xc α := by
  have h := V_X_V α
  have e : legS α = Complex.I • (V * Xc α * Vᴴ) := by
    rw [Xc, h, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  rw [e, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [← Matrix.mul_assoc, conjTranspose_mul_V, Matrix.one_mul]
  rw [Matrix.mul_assoc, conjTranspose_mul_V, Matrix.mul_one]

/-- `V† (J⊥ S_1 · S_2) V = J⊥ rungO`. -/
theorem Vh_rung_V (Jperp : ℝ) :
    Vᴴ * rungExchangeC Jperp * V = (magic Jperp).o.map (↑) := by
  have e : ∑ k, spinHalf k ⊗ₖ spinHalf k = V * rungO.map (↑) * Vᴴ := V_rungO_V.symm
  rw [rungExchangeC, e, Matrix.mul_smul, Matrix.smul_mul]
  simp only [← Matrix.mul_assoc, conjTranspose_mul_V, Matrix.one_mul]
  rw [Matrix.mul_assoc, conjTranspose_mul_V, Matrix.mul_one]
  ext i j
  simp [magic]

/-- In the magic basis the `R`-twisted leg exchange is `magicRotBond R`. -/
theorem conj_legRotExchange (R : Matrix (Fin 3) (Fin 3) ℝ) :
    (V ⊗ₖ V)ᴴ * legRotExchange R * (V ⊗ₖ V) = magicRotBond R := by
  rw [legRotExchange, magicRotBond, conjTranspose_kronecker, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Vh_legS_V, Vh_legS_V, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, smul_smul,
    mul_assoc, Complex.I_mul_I, mul_neg_one, neg_smul]

/-! ### Rotations of the rung basis -/

/-- `(∑ f) ⊗ (∑ g) = ∑∑ f ⊗ g`. -/
theorem sum_kronecker_sum {ι κ m : Type*} [Fintype ι] [Fintype κ] [Fintype m]
    (f : ι → Matrix m m ℂ) (g : κ → Matrix m m ℂ) :
    (∑ i, f i) ⊗ₖ (∑ k, g k) = ∑ i, ∑ k, f i ⊗ₖ g k := by
  ext p q
  simp [Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- **Rotating the rung basis** by a real orthogonal `Q` under which the generators transform
linearly, `Q X_{a,α} Qᵀ = ∑_β c_{αβ} X_{a,β}`, turns the twist `R` into `cᵀ R c`. -/
theorem conj_magicRotBond {Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ}
    {c : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : ∀ a α, Q.map (↑) * Xc (a, α) * (Q.map (↑))ᴴ = ∑ β, (c α β : ℂ) • Xc (a, β))
    (R : Matrix (Fin 3) (Fin 3) ℝ) :
    (Q.map (↑) ⊗ₖ Q.map (↑)) * magicRotBond R * (Q.map (↑) ⊗ₖ Q.map (↑))ᴴ =
      magicRotBond (cᵀ * R * c) := by
  rw [magicRotBond, magicRotBond, Matrix.mul_neg, Matrix.neg_mul, Finset.mul_sum,
    Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, kronecker_conj,
    hQ, sum_kronecker_sum, Matrix.smul_kronecker, Matrix.kronecker_smul, Finset.smul_sum,
    smul_smul]
  simp only [Fin.sum_univ_three, mul_apply, transpose_apply, Complex.ofReal_add,
    Complex.ofReal_mul]
  module

/-- `1` twist: the plain magic bond is the plain signed bond. -/
theorem magicRotBond_one (Jperp : ℝ) :
    magicRotBond 1 = signedBond (magic Jperp).C fun _ ↦ 1 := by
  rw [magicRotBond, signedBond, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_eq_single α (fun β _ h ↦ by simp [one_apply, Ne.symm h]) (by simp)]
  simp [bondC, Xc, magic]

/-- The `P` twist is the sign twist of the generic theorem. -/
theorem magicRotBond_pRot (Jperp : ℝ) :
    magicRotBond pRot = signedBond (magic Jperp).C (ladderA4 Jperp).sz := by
  rw [magicRotBond, signedBond, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_eq_single α (fun β _ h ↦ by
      fin_cases α <;> fin_cases β <;> simp_all [pRot]) (by simp)]
  rw [ladderA4_sz]
  fin_cases α <;> simp [bondC, Xc, magic, pRot]

/-- The cycle twist is the relabeling twist of the generic theorem. -/
theorem magicRotBond_permRot (Jperp : ℝ) :
    magicRotBond (permRot (finRotate 3)) = twistBond (magic Jperp).C (fun _ ↦ 1) labelCycle := by
  rw [magicRotBond, twistBond, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_eq_single (finRotate 3 α)
    (fun β _ h ↦ by simp only [permRot, of_apply, h, ↓reduceIte, Complex.ofReal_zero, zero_smul])
    (by simp)]
  simp [bondC, Xc, magic, permRot, labelCycle]

/-! ### The rotations -/

/-- The rotation of the rung (magic basis) that carries the axis cycle of `cBasis`: on the
triplet `e₁, e₂, e₃` it is a proper rotation, the singlet `e₄` is fixed. -/
noncomputable def Qc : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  rung !![-(√2 * √3 / 6), -(√2 / 2), -(√3 / 3), 0;
          -(√2 * √3 / 6), √2 / 2, -(√3 / 3), 0;
          √2 * √3 / 3, 0, -(√3 / 3), 0;
          0, 0, 0, 1]

set_option maxHeartbeats 4000000 in
-- One simp set serves all entries; each entry uses only some of the root identities.
set_option linter.unusedSimpArgs false in
theorem Qc_transpose_mul_self : Qcᵀ * Qc = 1 := by
  obtain ⟨ha, hb⟩ := sqrt_two_sq_and_sqrt_three_sq
  generalize √2 = a at ha ⊢
  generalize √3 = b at hb ⊢
  ext ⟨p, q⟩ ⟨r, s⟩
  fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;>
    simp [Qc, rung, mul_apply, Fintype.sum_prod_type, finProdFinEquiv, Fin.sum_univ_two,
      one_apply] <;> ring_nf <;> simp [ha, hb] <;> ring_nf

set_option maxHeartbeats 8000000 in
-- 6 generators × 16 entries with roots: entrywise `simp` is slow.
set_option linter.unusedSimpArgs false in
/-- Under `Qc` the generators transform with the coefficients `cBasis`. -/
theorem Qc_X (α : Fin 2 × Fin 3) :
    Qc * X α * Qcᵀ = ∑ β, cBasis α.2 β • X (α.1, β) := by
  obtain ⟨ha, hb⟩ := sqrt_two_sq_and_sqrt_three_sq
  have hb3 : √3 ^ 3 = 3 * √3 := by rw [pow_succ, hb]
  obtain ⟨a', k⟩ := α
  generalize √2 = a at ha ⊢
  generalize √3 = b at hb hb3 ⊢
  ext ⟨p, q⟩ ⟨r, s⟩
  fin_cases a' <;> fin_cases k <;> fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;>
    simp [Qc, X, X2, X2tab, cBasis, rung, mul_apply, Matrix.sum_apply, Fintype.sum_prod_type,
      finProdFinEquiv, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring_nf <;>
    simp [ha, hb, hb3] <;> ring_nf

set_option maxHeartbeats 4000000 in
-- 16 entries with roots: entrywise `simp` is slow.
set_option linter.unusedSimpArgs false in
/-- `Qc` fixes the rung term. -/
theorem Qc_rungO : Qc * rungO * Qcᵀ = rungO := by
  obtain ⟨ha, hb⟩ := sqrt_two_sq_and_sqrt_three_sq
  generalize √2 = a at ha ⊢
  generalize √3 = b at hb ⊢
  ext ⟨p, q⟩ ⟨r, s⟩
  fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;>
    simp [Qc, rungO, O4, rung, mul_apply, Fintype.sum_prod_type, finProdFinEquiv,
      Fin.sum_univ_two, diagonal_apply] <;> ring_nf <;> simp [ha, hb] <;> ring_nf

/-- The `π` rotation about `x` on the magic basis. -/
def Qf : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := rung (diagonal ![1, -1, 1, -1])

theorem Qf_transpose_mul_self : Qfᵀ * Qf = 1 := by
  ext ⟨p, q⟩ ⟨r, s⟩
  fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;>
    simp [Qf, rung, mul_apply, Fintype.sum_prod_type, finProdFinEquiv, Fin.sum_univ_two,
      one_apply, diagonal_apply]

set_option maxHeartbeats 4000000 in
-- 6 generators × 16 entries: entrywise `simp` is slow.
theorem Qf_X (α : Fin 2 × Fin 3) :
    Qf * X α * Qfᵀ = ∑ β, flipX α.2 β • X (α.1, β) := by
  obtain ⟨a', k⟩ := α
  ext ⟨p, q⟩ ⟨r, s⟩
  fin_cases a' <;> fin_cases k <;> fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;>
    simp [Qf, X, X2, X2tab, flipX, rung, mul_apply, Matrix.sum_apply, Fintype.sum_prod_type,
      finProdFinEquiv, Fin.sum_univ_two, Fin.sum_univ_three, diagonal_apply]

theorem Qf_rungO : Qf * rungO * Qfᵀ = rungO := by
  ext ⟨p, q⟩ ⟨r, s⟩
  fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;>
    simp [Qf, rungO, O4, rung, mul_apply, Fintype.sum_prod_type, finProdFinEquiv,
      Fin.sum_univ_two, diagonal_apply]

/-! ### Complexified rotations -/

/-- A real `Q` with `Qᵀ Q = 1` complexifies to a unitary. -/
theorem map_unitary {Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ} (hQ : Qᵀ * Q = 1) :
    (Q.map (↑) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * (Q.map (↑))ᴴ = 1 := by
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have h : (Q.map (↑) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)ᴴ =
      Complex.ofRealHom.mapMatrix Qᵀ := by
    ext i j; simp [conjTranspose_apply]
  rw [h, show (Q.map (↑) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) =
      Complex.ofRealHom.mapMatrix Q from rfl, ← map_mul, hQ', map_one]

/-- The complexified conjugation of a real conjugation identity. -/
theorem map_conj {Q A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ} (h : Q * A * Qᵀ = B) :
    (Q.map (↑) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * A.map (↑) * (Q.map (↑))ᴴ =
      B.map (↑) := by
  have e : (Q.map (↑) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)ᴴ =
      Complex.ofRealHom.mapMatrix Qᵀ := by
    ext i j; simp [conjTranspose_apply]
  rw [e, show (Q.map (↑) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) =
      Complex.ofRealHom.mapMatrix Q from rfl,
    show (A.map (↑) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) =
      Complex.ofRealHom.mapMatrix A from rfl, ← map_mul, ← map_mul, h]
  rfl

/-- The transformation law of the generators, complexified. -/
theorem map_conj_X {Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ} {c : Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ α, Q * X α * Qᵀ = ∑ β, c α.2 β • X (α.1, β)) (a : Fin 2) (α : Fin 3) :
    Q.map (↑) * Xc (a, α) * (Q.map (↑))ᴴ = ∑ β, (c α β : ℂ) • Xc (a, β) := by
  rw [Xc, map_conj (h (a, α))]
  ext i j
  simp [Xc, Matrix.sum_apply]

/-! ### The twisted partition functions -/

/-- Conjugating a twisted ring with an on-site term by the same unitary on every site. -/
theorem gibbsTrace_twisted_site_conj {d : Type} [Fintype d] [DecidableEq d] {L : ℕ}
    (U : Matrix d d ℂ) (hU : Uᴴ * U = 1) (hL : L ≠ 1)
    {B Bc B' Bc' : Matrix (d × d) (d × d) ℂ} {o o' : Matrix d d ℂ}
    (hB : (U ⊗ₖ U)ᴴ * B * (U ⊗ₖ U) = B') (hBc : (U ⊗ₖ U)ᴴ * Bc * (U ⊗ₖ U) = Bc')
    (ho : Uᴴ * o * U = o') (β : ℝ) :
    gibbsTrace (twistedRingHamiltonian B' Bc' L + siteSum o' L) β =
      gibbsTrace (twistedRingHamiltonian B Bc L + siteSum o L) β := by
  have hUU : (piTensor fun _ : Fin L ↦ U)ᴴ * piTensor (fun _ : Fin L ↦ U) = 1 :=
    piTensor_const_conjTranspose_mul_self U hU
  have hsite : (piTensor fun _ : Fin L ↦ U)ᴴ * siteSum o L * piTensor (fun _ : Fin L ↦ U) =
      siteSum o' L := by
    rw [siteSum, siteSum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h := conj_siteOp (fun _ : Fin L ↦ Uᴴ) (fun _ ↦ by rw [conjTranspose_conjTranspose, hU])
      j o
    simp only [conjTranspose_conjTranspose] at h
    rw [conjTranspose_piTensor, h, ho]
  rw [← conj_twistedRingHamiltonian U hU hL hB hBc, ← hsite, ← Matrix.add_mul, ← Matrix.mul_add,
    gibbsTrace_conj _ _ hUU]

/-- The physical twisted ladder in the magic basis. -/
theorem physicalTwistedZ_eq_magic (Jperp : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) {L : ℕ}
    (hL : L ≠ 1) (β : ℝ) :
    physicalTwistedZ Jperp R L β =
      gibbsTrace (twistedRingHamiltonian (magicRotBond 1) (magicRotBond R) L +
        siteSum ((magic Jperp).o.map (↑)) L) β :=
  (gibbsTrace_twisted_site_conj V conjTranspose_mul_V hL (conj_legRotExchange 1)
    (conj_legRotExchange R) (Vh_rung_V Jperp) β).symm

/-- Rotating every rung by `Q` turns the magic `R`-twisted ring into the `cᵀ R c`-twisted one. -/
theorem gibbsTrace_magic_rot {Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ}
    {c : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1) (hc : cᵀ * c = 1)
    (hX : ∀ α, Q * X α * Qᵀ = ∑ β, c α.2 β • X (α.1, β)) (hO : Q * rungO * Qᵀ = rungO)
    (Jperp : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) {L : ℕ} (hL : L ≠ 1) (β : ℝ) :
    gibbsTrace (twistedRingHamiltonian (magicRotBond 1) (magicRotBond R) L +
        siteSum ((magic Jperp).o.map (↑)) L) β =
      gibbsTrace (twistedRingHamiltonian (magicRotBond 1) (magicRotBond (cᵀ * R * c)) L +
        siteSum ((magic Jperp).o.map (↑)) L) β := by
  set U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (Q.map (↑))ᴴ
  have hU : Uᴴ * U = 1 := by rw [conjTranspose_conjTranspose]; exact map_unitary hQ
  have hcX := map_conj_X hX
  have conjB (R' : Matrix (Fin 3) (Fin 3) ℝ) :
      (U ⊗ₖ U)ᴴ * magicRotBond R' * (U ⊗ₖ U) = magicRotBond (cᵀ * R' * c) := by
    rw [conjTranspose_kronecker, conjTranspose_conjTranspose, ← conjTranspose_kronecker]
    exact conj_magicRotBond hcX R'
  have h1 : cᵀ * 1 * c = 1 := by rw [Matrix.mul_one, hc]
  have ho : Uᴴ * (magic Jperp).o.map (↑) * U = (magic Jperp).o.map (↑) := by
    rw [conjTranspose_conjTranspose]
    have : Q * (magic Jperp).o * Qᵀ = (magic Jperp).o := by
      simp only [magic, Matrix.mul_smul, Matrix.smul_mul, hO]
    exact map_conj this
  have := gibbsTrace_twisted_site_conj U hU hL (conjB 1) (conjB R) ho β
  rw [h1] at this
  exact this.symm

/-- **The `P`-twisted ladder** is the sign-twisted magic ring of the generic theorem. -/
theorem physicalTwistedZ_pRot (Jperp : ℝ) {L : ℕ} (hL : L ≠ 1) (β : ℝ) :
    physicalTwistedZ Jperp pRot L β =
      SingleSite.partitionFunction (magic Jperp).C (magic Jperp).o L (ladderA4 Jperp).sz β := by
  rw [physicalTwistedZ_eq_magic Jperp pRot hL, SingleSite.partitionFunction,
    SingleSite.hamiltonian, magicRotBond_one Jperp, magicRotBond_pRot Jperp]

/-- **The `C`-twisted ladder** (`2π/3` about `z`) is the cyclically relabeled magic ring of the
generic theorem. -/
theorem physicalTwistedZ_cRot (Jperp : ℝ) {L : ℕ} (hL : L ≠ 1) (β : ℝ) :
    physicalTwistedZ Jperp cRot L β =
      twistPartitionFunction (magic Jperp).C (magic Jperp).o L (fun _ ↦ 1) labelCycle β := by
  rw [physicalTwistedZ_eq_magic Jperp cRot hL,
    gibbsTrace_magic_rot Qc_transpose_mul_self cBasis_transpose_mul_self Qc_X Qc_rungO Jperp cRot
      hL β, cBasis_conj_cRot, twistPartitionFunction, twistHamiltonian, magicRotBond_one Jperp,
    magicRotBond_permRot Jperp]

/-- **The twist by `C⁻¹`** gives the same partition function. -/
theorem physicalTwistedZ_cRot_transpose (Jperp : ℝ) {L : ℕ} (hL : L ≠ 1) (β : ℝ) :
    physicalTwistedZ Jperp cRotᵀ L β = physicalTwistedZ Jperp cRot L β := by
  rw [physicalTwistedZ_eq_magic Jperp cRotᵀ hL, physicalTwistedZ_eq_magic Jperp cRot hL,
    gibbsTrace_magic_rot Qf_transpose_mul_self flipX_transpose_mul_self Qf_X Qf_rungO Jperp cRot
      hL β, flipX_conj_cRot]

end CertifiedGaps.HeisenbergLadder.Magic
