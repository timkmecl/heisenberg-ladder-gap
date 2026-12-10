/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import LadderRay.ChecksJ
import LadderRay.ChecksEps

/-!
# Uniform gaps for all rung couplings `J⊥ ≥ 1`

**Theorem** (`ray_gap`). Assume the inputs of the ray certificate (`RayInputs`):
1. the `531` grid enclosures `lo ≤ log Tr e^{-b H_n(g; x)} ≤ hi` of `gridData` (verified spectra of the
   twisted ladders on `4, 6, 8` rungs at the grid couplings), and
2. for each of the `49` intervals a trial vector on `64` rungs with Rayleigh bounds `e_leg`, `e_rung` per
   rung for the leg and rung parts (an MPS, evaluated in ball arithmetic).

Then for every `J⊥ ≥ 1` and every even `L ≥ 32` the ground state of `H_L(J⊥)` is unique and
`Δ_L > 0.1134`; moreover `Δ_L > 0.054 J⊥` for `J⊥ ≥ 3`.

Everything between the inputs and the conclusion is checked by the kernel: log-convexity in the coupling
(`LadderRay.LogConvex`), the interval tables with rational `exp` bounds (`LadderRay.IntervalTable`), the
seeds with the affine shift (`LadderRay.Seed`), the sector form of the traces and the doubling chains
(Lu's `LiftedSeed`, `ChainCertificate`, and the ladder model of `HeisenbergLadder*`), and the coverage of
`[1, 3]` (`J` form) and `(0, 1/3]` (`ε` form, `J⊥ = 1/ε`).
-/

open Real

namespace CertifiedGaps.HeisenbergLadder.Ray

open CertifiedGaps CertifiedGaps.HeisenbergLadder.Magic

/-! ### Coverage -/

/-- Consecutive intervals `[a, x₁], [x₁, x₂], …, [·, b]`. -/
def covers : List RayInterval → ℚ → ℚ → Bool
  | [], a, b => decide (a = b)
  | iv :: rest, a, b => decide (iv.x0 = a) && covers rest iv.x1 b

theorem covers_exists : ∀ (l : List RayInterval) (a b : ℚ), covers l a b = true → l ≠ [] →
    ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ b → ∃ iv ∈ l, (iv.x0 : ℝ) ≤ x ∧ x ≤ iv.x1
  | [], _, _, _, h, _, _, _ => (h rfl).elim
  | iv :: rest, a, b, hc, _, x, ha, hb => by
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨h0, hc⟩ := hc
    by_cases hx : x ≤ iv.x1
    · exact ⟨iv, List.mem_cons_self .., by rw [h0]; exact ha, hx⟩
    · push Not at hx
      rcases rest with _ | ⟨iv', rest'⟩
      · simp only [covers, decide_eq_true_eq] at hc
        rw [hc] at hx; exact absurd hb (not_le.2 hx)
      · obtain ⟨iv'', hmem, h⟩ := covers_exists (iv' :: rest') iv.x1 b hc (List.cons_ne_nil _ _) x
          hx.le hb
        exact ⟨iv'', List.mem_cons_of_mem _ hmem, h⟩

theorem jIntervals_cover : covers jIntervals 1 3 = true := by decide +kernel
theorem epsIntervals_cover : covers epsIntervals 0 (1 / 3) = true := by decide +kernel

/-! ### The theorem -/

/-- **The inputs of the ray certificate**: the grid enclosures and one trial vector per interval. -/
def RayInputs : Prop :=
  GridHolds gridData ∧ ∀ iv ∈ jIntervals ++ epsIntervals, TrialHolds iv.eLeg iv.eRung

theorem gap_J_part (h : RayInputs) {J : ℝ} (h1 : 1 ≤ J) (h3 : J ≤ 3) {L : ℕ} (hL : 32 ≤ L)
    (hLe : Even L) : GapGT (physicalSpectrum J L) (1134 / 10000) := by
  obtain ⟨iv, hmem, hx0, hx1⟩ := covers_exists jIntervals 1 3 jIntervals_cover (by decide) J
    (by exact_mod_cast h1) (by exact_mod_cast h3)
  obtain ⟨hok, hm, hg⟩ := jIntervals_ok iv hmem
  have htr := h.2 iv (List.mem_append_left _ hmem)
  refine (iv.gap_J h.1 hm hok htr hx0 hx1 hL hLe).mono ?_
  have : ((1134 / 10000 : ℚ) : ℝ) ≤ iv.gap := by exact_mod_cast hg
  push_cast at this
  exact this

theorem gap_eps_part (h : RayInputs) {J : ℝ} (h3 : 3 ≤ J) {L : ℕ} (hL : 32 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum J L) (54 / 1000 * J) := by
  have hJ : 0 < J := by linarith
  set ε := 1 / J with hε
  have hεpos : 0 < ε := by positivity
  have hε3 : ε ≤ ((1 / 3 : ℚ) : ℝ) := by
    rw [hε]; push_cast; exact one_div_le_one_div_of_le (by norm_num) h3
  obtain ⟨iv, hmem, hx0, hx1⟩ := covers_exists epsIntervals 0 (1 / 3) epsIntervals_cover
    (by decide) ε (by exact_mod_cast hεpos.le) hε3
  obtain ⟨hok, hm, hg⟩ := epsIntervals_ok iv hmem
  have htr := h.2 iv (List.mem_append_right _ hmem)
  have := iv.gap_eps h.1 hm hok htr hεpos hx0 hx1 hL hLe
  rw [hε, one_div_one_div, div_div_eq_mul_div, div_one] at this
  refine this.mono ?_
  have : ((54 / 1000 : ℚ) : ℝ) ≤ iv.gap := by exact_mod_cast hg
  push_cast at this
  nlinarith

/-- **Uniform gaps for all `J⊥ ≥ 1`.** From the inputs of the ray certificate, for every `J⊥ ≥ 1` and
every even `L ≥ 32`, `H_L(J⊥)` has a nondegenerate ground state and gap `Δ_L > 0.1134`, and
`Δ_L > 0.054 J⊥` if `J⊥ ≥ 3`. -/
theorem ray_gap (h : RayInputs) {J : ℝ} (hJ : 1 ≤ J) {L : ℕ} (hL : 32 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum J L) (1134 / 10000) ∧
      (3 ≤ J → GapGT (physicalSpectrum J L) (54 / 1000 * J)) := by
  refine ⟨?_, fun h3 ↦ gap_eps_part h h3 hL hLe⟩
  rcases le_total J 3 with h3 | h3
  · exact gap_J_part h hJ h3 hL hLe
  · exact (gap_eps_part h h3 hL hLe).mono (by nlinarith)

end CertifiedGaps.HeisenbergLadder.Ray

#print axioms CertifiedGaps.HeisenbergLadder.Ray.ray_gap
