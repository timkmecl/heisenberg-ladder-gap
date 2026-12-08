/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import CertifiedGaps.Models.HeisenbergLadderSeed
import CertifiedGaps.Trace.Eisenstein

/-!
# The twisted ladder as an integer matrix over `ℤ[ω]`

The twisted physical ladder `physicalTwisted 1 R L` (`R = 1, P, C`) is, up to the factor `8`, a
ring of one two-rung bond over the Eisenstein integers `ℤ[ω]`, `ω = e^{2πi/3}`:

  `8 H_L(R) = ∑ⱼ bondE z_{j}`,   `bondE z = 2 legE z + rungE ⊗ 1 + 1 ⊗ rungE`,

with the phase `z = 1, -1, ω` of the twist on the closing bond (`ringE_map`). `legE z` is `4 S · S`
along both legs (the flip entries `2z`, `2z̄`), `rungE` is `4 S · S` on a rung, and the rung term
of every rung is split evenly between its two bonds.
-/

open Matrix
open scoped Kronecker

namespace CertifiedGaps.HeisenbergLadder.Stage3

open Trace Trace.EisensteinInt SpinHalf Magic SpinOneHeisenberg

/-- A rung: the spins of legs `0` and `1` (`0` is spin up). -/
abbrev Rung := Fin 2 × Fin 2

/-! ### Two spins one-half -/

/-- `4 S · S'` of two spins one-half with the phase `z` on the flip `↑↓ → ↓↑`
(`2z`, its conjugate `2z̄` on the reverse flip). -/
def ex2 (z : EisensteinInt) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) EisensteinInt := fun p q ↦
  if p = q then (if p.1 = p.2 then 1 else -1)
  else if p.1 = q.2 ∧ p.2 = q.1 then (if q.1 = 0 then z + z else conj z + conj z) else 0

/-- The rotated exchange `∑_{αβ} R_{αβ} S^α ⊗ S^β` of two spins one-half. -/
noncomputable def rotEx2 (R : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ α, ∑ β, (R α β : ℂ) • (spinHalf α ⊗ₖ spinHalf β)

/-- The phase of each twist: `1`, `-1`, `ω`. -/
def twistPhase : Fin 3 → EisensteinInt := ![1, -1, omega]

/-- The rotation of each twist: `1`, `P`, `C`. -/
noncomputable def twistRot : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := ![1, pRot, cRot]

theorem sqrt3_mul_self : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)

/-- **The rotated exchange is the integer exchange with the twist phase**, entry by entry. -/
theorem rotEx2_eq (g : Fin 3) :
    (4 : ℂ) • rotEx2 (twistRot g) = (ex2 (twistPhase g)).map toComplex := by
  ext ⟨a, b⟩ ⟨c, e⟩
  fin_cases g <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
    simp [rotEx2, twistRot, twistPhase, ex2, spinHalf, pRot, cRot, Fin.sum_univ_three,
      kroneckerMap_apply, conj, toComplex_apply, omegaC, Complex.ext_iff, one_apply] <;>
    ring_nf <;> norm_num

/-! ### The leg bond -/

/-- `4 S · S` along both legs between two rungs, with the phase `z` on the flips. -/
def legE (z : EisensteinInt) : Matrix (Rung × Rung) (Rung × Rung) EisensteinInt := fun p q ↦
  (if p.1.2 = q.1.2 ∧ p.2.2 = q.2.2 then ex2 z (p.1.1, p.2.1) (q.1.1, q.2.1) else 0) +
    (if p.1.1 = q.1.1 ∧ p.2.1 = q.2.1 then ex2 z (p.1.2, p.2.2) (q.1.2, q.2.2) else 0)

/-- The entries of the leg exchange: the rotated exchange of each leg, the other leg fixed. -/
theorem legRotExchange_apply (R : Matrix (Fin 3) (Fin 3) ℝ) (p q : Rung × Rung) :
    legRotExchange R p q =
      (if p.1.2 = q.1.2 ∧ p.2.2 = q.2.2 then rotEx2 R (p.1.1, p.2.1) (q.1.1, q.2.1) else 0) +
        (if p.1.1 = q.1.1 ∧ p.2.1 = q.2.1 then rotEx2 R (p.1.2, p.2.2) (q.1.2, q.2.2) else 0) := by
  obtain ⟨⟨x0, x1⟩, ⟨y0, y1⟩⟩ := p
  obtain ⟨⟨u0, u1⟩, ⟨v0, v1⟩⟩ := q
  simp only [legRotExchange, rotEx2, Matrix.sum_apply, Fin.sum_univ_two, Matrix.smul_apply,
    kroneckerMap_apply, legS, smul_eq_mul, Fin.isValue, ite_true,
    show ((1 : Fin 2) = 0) = False from by decide, ite_false]
  by_cases h1 : x1 = u1 <;> by_cases h2 : y1 = v1 <;> by_cases h3 : x0 = u0 <;>
    by_cases h4 : y0 = v0 <;> simp [h1, h2, h3, h4, one_apply]

/-- **The leg bond over `ℤ[ω]`**: `4 ∑_a ∑_{αβ} R_{αβ} S^α_a ⊗ S^β_a = legE z`. -/
theorem legE_map (g : Fin 3) :
    (4 : ℂ) • legRotExchange (twistRot g) = (legE (twistPhase g)).map toComplex := by
  ext p q
  rw [Matrix.smul_apply, legRotExchange_apply, map_apply, legE, map_add, smul_eq_mul, mul_add]
  have h := fun a b c e ↦ congrFun (congrFun (rotEx2_eq g) (a, b)) (c, e)
  simp only [Matrix.smul_apply, map_apply, smul_eq_mul] at h
  congr 1 <;> split_ifs <;> simp [h]

/-- The twist `1` is the identity rotation. -/
theorem twistRot_zero : twistRot 0 = 1 := rfl

/-- **The rung term**: `4 S · S = ex2 1` on a rung. -/
theorem rungExchangeC_map : (4 : ℂ) • rungExchangeC 1 = (ex2 1).map toComplex := by
  have h := rotEx2_eq 0
  rw [twistRot_zero, show twistPhase 0 = 1 from rfl] at h
  rw [rungExchangeC, ← h, rotEx2]
  simp only [Complex.ofReal_one, one_smul]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_eq_single α (fun β _ hβ ↦ by rw [one_apply_ne' hβ]; simp) (by simp)]
  simp

/-! ### The ring -/

/-- `4 S · S` on a rung. -/
def rungE : Matrix Rung Rung EisensteinInt := ex2 1

/-- **The bond** `8 (h_legs + (h_rung ⊗ 1 + 1 ⊗ h_rung) / 2)` over `ℤ[ω]`, with the phase `z` on
the leg flips. -/
def bondE (z : EisensteinInt) : Matrix (Rung × Rung) (Rung × Rung) EisensteinInt :=
  legE z + legE z + rungE ⊗ₖ (1 : Matrix Rung Rung EisensteinInt) +
    (1 : Matrix Rung Rung EisensteinInt) ⊗ₖ rungE

/-- **The twisted ladder over `ℤ[ω]`**: `8 H_n(g)`. -/
def ringE (n : ℕ) (g : Fin 3) : Matrix (Fin n → Rung) (Fin n → Rung) EisensteinInt :=
  twistedRingHamiltonian (bondE 1) (bondE (twistPhase g)) n

variable {d : Type} [Fintype d] [DecidableEq d]

omit [Fintype d] in
/-- Bonds add. -/
theorem twistedRing_add (B Bc C : Matrix (d × d) (d × d) ℂ) (L : ℕ) :
    twistedRingHamiltonian (B + C) (Bc + C) L =
      twistedRingHamiltonian B Bc L + twistedRingHamiltonian C C L := by
  simp only [twistedRingHamiltonian, ite_self, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> rw [bondOp_add]

omit [Fintype d] in
/-- Bonds scale. -/
theorem twistedRing_smul (c : ℂ) (B Bc : Matrix (d × d) (d × d) ℂ) (L : ℕ) :
    twistedRingHamiltonian (c • B) (c • Bc) L = c • twistedRingHamiltonian B Bc L := by
  simp only [twistedRingHamiltonian, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> rw [bondOp_smul]

omit [Fintype d] in
/-- **A site sum as a ring of bonds**: every site term split between its two bonds. -/
theorem twistedRing_site {L : ℕ} (hL : 2 ≤ L) (A : Matrix d d ℂ) :
    twistedRingHamiltonian (A ⊗ₖ (1 : Matrix d d ℂ) + (1 : Matrix d d ℂ) ⊗ₖ A)
      (A ⊗ₖ (1 : Matrix d d ℂ) + (1 : Matrix d d ℂ) ⊗ₖ A) L = (2 : ℂ) • siteSum A L := by
  rw [twistedRing_add, twistedRingHamiltonian_self, twistedRingHamiltonian_self, two_smul]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [bondOp_kronecker (ne_finRotate hL j), siteOp]
    congr 1; funext i; split_ifs <;> rfl
  · rw [siteSum, ringHamiltonian, ← Equiv.sum_comp (finRotate L) (fun j ↦ siteOp j A)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [bondOp_kronecker (ne_finRotate hL j), siteOp]
    congr 1; funext i
    rcases eq_or_ne i j with rfl | hij
    · rw [ite_eq_left rfl, ite_eq_right (ne_finRotate hL i)]
    · rw [ite_eq_right hij]

/-- Entry maps commute with Kronecker products. -/
theorem kronecker_map_toComplex {l m : Type*} (A : Matrix l l EisensteinInt)
    (B : Matrix m m EisensteinInt) : (A ⊗ₖ B).map toComplex = A.map toComplex ⊗ₖ B.map toComplex := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp [kroneckerMap_apply, map_mul]

/-- The bond over `ℂ`. -/
theorem bondE_map (g : Fin 3) :
    (bondE (twistPhase g)).map toComplex =
      (8 : ℂ) • legRotExchange (twistRot g) +
        (4 : ℂ) • (rungExchangeC 1 ⊗ₖ (1 : Matrix Rung Rung ℂ) +
          (1 : Matrix Rung Rung ℂ) ⊗ₖ rungExchangeC 1) := by
  have h1 : (1 : Matrix Rung Rung EisensteinInt).map toComplex = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  have hadd : ∀ A B : Matrix (Rung × Rung) (Rung × Rung) EisensteinInt,
      (A + B).map toComplex = A.map toComplex + B.map toComplex :=
    fun A B ↦ Matrix.map_add _ (map_add toComplex) A B
  rw [bondE, hadd, hadd, hadd, kronecker_map_toComplex,
    kronecker_map_toComplex, h1, rungE, ← rungExchangeC_map, ← legE_map, smul_add,
    smul_kronecker, kronecker_smul]
  module

/-- **The twisted ladder over `ℤ[ω]`** is `8 H_n(R)`, `R = 1, P, C`. -/
theorem ringE_map {n : ℕ} (hn : 2 ≤ n) (g : Fin 3) :
    (ringE n g).map toComplex = (8 : ℂ) • physicalTwisted 1 (twistRot g) n := by
  have h : (twistedRingHamiltonian (bondE 1) (bondE (twistPhase g)) n).map toComplex =
      twistedRingHamiltonian ((bondE (twistPhase 0)).map toComplex)
        ((bondE (twistPhase g)).map toComplex) n :=
    twistedRingHamiltonian_map _ _ n toComplex.toAddMonoidHom
  rw [ringE, h]
  rw [bondE_map, bondE_map, twistedRing_add, twistedRing_smul, twistedRing_smul,
    twistedRing_site hn, physicalTwisted, twistRot_zero, smul_add, smul_smul]
  norm_num

end CertifiedGaps.HeisenbergLadder.Stage3
