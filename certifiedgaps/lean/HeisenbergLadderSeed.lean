/-
Copyright (c) 2026 Tim Kmecl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Kmecl
-/
import CertifiedGaps.Models.HeisenbergLadderTwisted
import CertifiedGaps.Seed.LiftedSeed

/-!
# The seed of the isotropic ladder at `(32, 99/5)`

The seed `P_s(32, 99/5) ≥ 1 - εₛ`, `P_τ(64, 99/5) ≥ 1 - εₜ` of the two-leg ladder at
`J⊥ = 1` (Kmecl, *A uniform spectral gap for the isotropic two-leg spin-½ Heisenberg ladder*,
moment-and-trial seed), as an instance of the generic `LiftedSeed.purities`:

* the table at `b₀ = 11`, `κ = a = 115607/100000`: enclosures of the shifted traces
  `e^{-b₀ a n} Z_n(b₀, R)` of the physical ladder twisted by `R = 1, P, C` at `n = 4, 6, 8`
  (`physicalTwistedZ`);
* the filters `x⁴ (x² - t)²` with caps `v` in all three sectors, masses at order `q = 8`, the seed
  length `k = q r = 16` (so `n₀ = 32`), the lifting `β = (9/5) b₀ = 99/5`.

The sector form of the three traces is proved (`sectorApprox_ion`, `physicalTwistedZ_pRot`,
`physicalTwistedZ_cRot`). The remaining inputs are the table (`LadderTable`) and one eigenvalue of
the physical `H₆₄` below `-64a` (a trial state), both certified numerically in
`models/heisenberg_ladder_isotropic`.

## Main results

* `ladderSeed_valid`: the rational conditions, by `decide`.
* `seed_of_inputs`: the two purity bounds from the table and the trial state.
-/

open Finset Real Matrix
open scoped Kronecker

namespace CertifiedGaps.HeisenbergLadder.Magic

open SpinOneHeisenberg SpinHalf

/-! ### The data -/

/-- Lower ends of the table: rows `n = 4, 6, 8`, columns the twists `1, P, C`. -/
def tableLoRows : List (List ℚ) :=
  [[8621556135595e-12, 397948416009e-12, 1017052845332e-12],
   [2335272307598e-12, 721572267055e-12, 1002273259288e-12],
   [1474142006175e-12, 875509733307e-12, 1005841543387e-12]]

/-- Upper ends of the table. -/
def tableHiRows : List (List ℚ) :=
  [[8621556135652e-12, 397948416018e-12, 1017052845352e-12],
   [2335272307929e-12, 721572267742e-12, 1002273260236e-12],
   [1474142021462e-12, 875509826141e-12, 1005841649411e-12]]

/-- A table entry at a length `n ∈ {4, 6, 8}`. -/
def tableAt (rows : List (List ℚ)) (g : Fin 3) (n : ℕ) : Option ℚ :=
  if n ∈ [4, 6, 8] then some ((rows.getD ((n - 4) / 2) []).getD g 0) else none

/-- The table of shifted traces at `b₀ = 11`. -/
def ladderTable : TraceBounds 2 where
  lengths := [4, 6, 8]
  lo := tableAt tableLoRows
  hi := tableAt tableHiRows

/-- The rational data of the seed at `(32, 99/5)`. -/
def ladderSeed : LiftedSeed where
  table := ladderTable
  filter := ![some (2, [-7 / 100, 0, 1]), some (2, [-1 / 20, 0, 1]), some (2, [-11 / 100, 0, 1])]
  cap := ![some (100121 / 100000), some (10399 / 20000), some (38697 / 50000)]
  q := 8
  mass := ![1012283724598e-12, 6442110529e-12, 149658072039e-12]
  r := 2
  j := 5
  l := 9
  D := 113070321e-8
  E := 103556126e-8
  tau := 104348976e-8
  tau0 := 105934675e-8
  t₀ := 9598804e-7
  steps := [99997634e-8, 99999188e-8, 99999189e-8]
  Rq := 1071797e-8
  spatialDefect := 1129392e-8
  thermalDefect := 2109618e-8
  beta := 11
  kappa := 115607 / 100000

/-! The conditions of `ladderSeed.Valid`, each checked by its own `decide`. -/

theorem ladderSeed_filters :
    ∀ s : Fin (ladderSeed.low.scheme.m + 1), ladderSeed.low.FilterCheck s := by
  decide +kernel
theorem ladderSeed_masses :
    ∀ s : Fin 3, OptLE (ladderSeed.table.hiS SectorScheme.ion s ladderSeed.q)
      (ladderSeed.mass s) := by
  decide +kernel
theorem ladderSeed_shapeValid : ladderSeed.ShapeValid := by decide +kernel
theorem ladderSeed_liftValid : ladderSeed.LiftValid := by decide +kernel
theorem ladderSeed_spatialValid : ladderSeed.SpatialValid := by decide +kernel
theorem ladderSeed_thermalValid : ladderSeed.ThermalValid := by decide +kernel

theorem ladderSeed_valid : ladderSeed.Valid :=
  ⟨ladderSeed_filters, ladderSeed_masses, ladderSeed_shapeValid, ladderSeed_liftValid,
    ladderSeed_spatialValid, ladderSeed_thermalValid⟩

/-! ### The traces -/

/-- The three traces: the physical ladder twisted by `1`, `P = π` about `z`, `C = 2π/3` about
`z`. -/
noncomputable def ladderTraces : Fin 3 → ℕ → ℝ → ℝ :=
  ![physicalTwistedZ 1 1, physicalTwistedZ 1 pRot, physicalTwistedZ 1 cRot]

/-- **The trace table.** The shifted traces `e^{-11 a n} Z_n(11, R)`, `a = 115607/100000`, of the
physical ladder twisted by `R = 1, P, C` lie strictly between the table ends at `n = 4, 6, 8`. -/
def LadderTable : Prop :=
  ladderTable.HoldsStrict fun g n ↦ shiftedTrace 11 (115607 / 100000) n (ladderTraces g n 11)

/-- The leg exchange twisted by a real matrix is Hermitian. -/
theorem legRotExchange_isHermitian (R : Matrix (Fin 3) (Fin 3) ℝ) :
    (legRotExchange R).IsHermitian := by
  refine isSelfAdjoint_sum _ fun a _ ↦ isSelfAdjoint_sum _ fun α _ ↦
    isSelfAdjoint_sum _ fun β _ ↦ ?_
  change ((R α β : ℂ) • (legS (a, α) ⊗ₖ legS (a, β)))ᴴ = _
  rw [conjTranspose_smul, conjTranspose_kronecker, (legS_isHermitian _).eq,
    (legS_isHermitian _).eq, Complex.star_def, Complex.conj_ofReal]

/-- The twisted ladder is Hermitian. -/
theorem physicalTwisted_isHermitian (Jperp : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (L : ℕ) :
    (physicalTwisted Jperp R L).IsHermitian := by
  refine (twistedRingHamiltonian_isHermitian (legRotExchange_isHermitian 1)
    (legRotExchange_isHermitian R) L).add ?_
  refine isSelfAdjoint_sum _ fun j _ ↦ siteOp_isHermitian j ?_
  show (rungExchangeC Jperp)ᴴ = rungExchangeC Jperp
  rw [rungExchangeC, conjTranspose_smul, conjTranspose_sum, Complex.star_def, Complex.conj_ofReal]
  simp only [conjTranspose_kronecker, (spinHalf_isHermitian _).eq]

/-- The untwisted trace is the partition function of the magic ring. -/
theorem physicalTwistedZ_one (Jperp : ℝ) {L : ℕ} (hL : L ≠ 1) (β : ℝ) :
    physicalTwistedZ Jperp 1 L β = (magic Jperp).partitionFunction L β := by
  rw [physicalTwistedZ_eq_magic Jperp 1 hL, RPRing.partitionFunction,
    RPRing.hamiltonian_eq_singleSite _ rfl, SingleSite.hamiltonian, magicRotBond_one Jperp]
  rfl

/-- **Sector form of the three physical traces** at every `β ≥ 0` on finitely many lengths
`n ≥ 2`. -/
theorem sectorApprox_ladderTraces {β : ℝ} (hβ : 0 ≤ β) (ns : Finset ℕ) (hns : ∀ n ∈ ns, 2 ≤ n) :
    SectorApprox SectorScheme.ion (fun g n ↦ ladderTraces g n β) ns := by
  refine (sectorApprox_ion 1 hβ ns hns).congr fun g n hn ↦ ?_
  have hn1 : n ≠ 1 := by have := hns n hn; omega
  fin_cases g
  · exact (physicalTwistedZ_one 1 hn1 β).symm
  · exact (physicalTwistedZ_pRot 1 hn1 β).symm
  · exact (physicalTwistedZ_cRot 1 hn1 β).symm

/-! ### The seed -/

theorem ladderSeed_k : ladderSeed.k = 16 := rfl

theorem ladderSeed_beta : ((ladderSeed.beta : ℚ) : ℝ) = 11 := by norm_num [ladderSeed]

theorem ladderSeed_kappa : ((ladderSeed.kappa : ℚ) : ℝ) = 115607 / 100000 := by
  norm_num [ladderSeed]

theorem ladderSeed_liftBeta : ((ladderSeed.liftBeta : ℚ) : ℝ) = 99 / 5 := by
  norm_num [ladderSeed, LiftedSeed.liftBeta]

theorem ladderSeed_lengths₀ : ∀ n ∈ ladderSeed.lengths₀, 2 ≤ n := by
  intro n hn
  simp only [LiftedSeed.lengths₀, ladderSeed, ladderTable, LiftedSeed.k, mem_union,
    List.mem_toFinset, List.mem_cons, List.not_mem_nil, mem_insert, mem_singleton, or_false] at hn
  omega

theorem ladderSeed_lengths₁ : ∀ n ∈ ladderSeed.lengths₁, 2 ≤ n := by
  intro n hn
  simp only [LiftedSeed.lengths₁, ladderSeed, LiftedSeed.k, mem_insert, mem_singleton] at hn
  omega

/-- **The seed at `(32, 99/5)` from its inputs.** From the trace table at `b₀ = 11` and one
eigenvalue of the physical `H₆₄` below `-64a`:
`P_s(32, 99/5) ≥ 1 - 0.01129392` and `P_τ(64, 99/5) ≥ 1 - 0.02109618` (purities of the magic
ring, whose spectrum is the physical one). -/
theorem seed_of_inputs (htab : LadderTable)
    (htrial : ∃ i, physicalSpectrum 1 64 i < -(115607 / 100000 * 64)) :
    1 - (1129392e-8 : ℝ) ≤ (magic 1).spatialPurity 32 (99 / 5) ∧
      1 - (2109618e-8 : ℝ) ≤ (magic 1).thermalPurity 64 (99 / 5) := by
  have hrep : ∀ g, BoltzmannRep (ladderTraces g ladderSeed.k) := fun g ↦ by
    fin_cases g <;>
      exact boltzmannRep_gibbsTrace (physicalTwisted_isHermitian _ _ _)
  have hE : ∀ β, ladderTraces 0 (4 * ladderSeed.k) β =
      ∑ i, exp (-(β * (magic 1).spectrum (4 * ladderSeed.k) i)) := fun β ↦ by
    change physicalTwistedZ 1 1 (4 * ladderSeed.k) β = _
    rw [physicalTwistedZ_one 1 (by decide), RPRing.partitionFunction_eq_sum]
  have htrial' : ∃ i, (magic 1).spectrum (4 * ladderSeed.k) i <
      -((ladderSeed.kappa : ℝ) * ((4 * ladderSeed.k : ℕ) : ℝ)) := by
    rw [show 4 * ladderSeed.k = 64 from rfl, ladderSeed_kappa,
      ← physicalSpectrum_eq_magic 1 (by decide)]
    push_cast
    exact htrial
  have hpos : 0 < ladderTraces 0 (2 * ladderSeed.k) ladderSeed.liftBeta := by
    change 0 < physicalTwistedZ 1 1 (2 * ladderSeed.k) _
    rw [physicalTwistedZ_one 1 (by decide)]
    exact (magic 1).partitionFunction_pos _ _
  have htab' : ladderSeed.table.HoldsStrict
      (fun g n ↦ shiftedTrace ladderSeed.beta ladderSeed.kappa n
        (ladderTraces g n ladderSeed.beta)) := by
    rw [ladderSeed_beta, ladderSeed_kappa]
    exact htab
  obtain ⟨h1, h2⟩ := LiftedSeed.purities ladderSeed_valid (Z := ladderTraces)
    (sectorApprox_ladderTraces (by rw [ladderSeed_beta]; norm_num) _ ladderSeed_lengths₀)
    (sectorApprox_ladderTraces (by rw [ladderSeed_liftBeta]; norm_num) _ ladderSeed_lengths₁)
    htab' hrep _ hE htrial' hpos
  have e1 : ((ladderSeed.spatialDefect : ℚ) : ℝ) = 1129392e-8 := by norm_num [ladderSeed]
  have e2 : ((ladderSeed.thermalDefect : ℚ) : ℝ) = 2109618e-8 := by norm_num [ladderSeed]
  have z (n : ℕ) (hn : n ≠ 1) (β : ℝ) : ladderTraces 0 n β = (magic 1).partitionFunction n β :=
    physicalTwistedZ_one 1 hn β
  rw [ladderSeed_liftBeta, show 4 * ladderSeed.k = 64 from rfl,
    show 2 * ladderSeed.k = 32 from rfl, e1, z 64 (by decide), z 32 (by decide)] at h1
  rw [ladderSeed_liftBeta, show 4 * ladderSeed.k = 64 from rfl, e2, z 64 (by decide),
    z 64 (by decide)] at h2
  refine ⟨?_, ?_⟩
  · rw [RPRing.spatialPurity, show 2 * 32 = 64 from rfl]; exact h1
  · rw [RPRing.thermalPurity]; exact h2

end CertifiedGaps.HeisenbergLadder.Magic
