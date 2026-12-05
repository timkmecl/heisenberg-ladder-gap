# What the Lean proof says: verbatim, for checking

Everything below is copied from the Lean files of CertifiedGaps with the patch in [`certifiedgaps/patches/`](certifiedgaps/patches/) applied.
- **Lu (existing library)** means the definition was already in Lu's repository before our work and is used by his other records. If you trust Lu's library, you can skip reading these.
- **NEW (this PR)** means we added it. These are what you must read yourself.

You do **not** need to read any proofs (the text after `:= by`). The Lean kernel checks them. What you check is that the *statements* and the *definitions they use* mean what you think.

---

## 1. The result

### gap_of_inputs
`Models/HeisenbergLadderGap.lean`, lines 48–63, NEW (this PR)

```lean
/-- **The spectral gap of the isotropic two-leg ladder.** From the trace table and the trial
state, every even ring of `L ≥ 32` rungs has a nondegenerate ground state and gap
`Δ_L > log 17.15473 / (99/5)`. -/
theorem gap_of_inputs (htab : LadderTable)
    (htrial : ∃ i, physicalSpectrum 1 64 i < -(115607 / 100000 * 64)) {L : ℕ} (hL : 32 ≤ L)
    (hLe : Even L) :
    GapGT (physicalSpectrum 1 L) (Real.log 17.15473 / (99 / 5)) := by
  obtain ⟨hs, ht⟩ := seed_of_inputs htab htrial
  have es : ((chain32.sAt 0 : ℚ) : ℝ) = 1129392e-8 := by
    norm_num [chain32, ChainCertificate.sAt]
  have et : ((chain32.tAt 0 : ℚ) : ℝ) = 2109618e-8 := by
    norm_num [chain32, ChainCertificate.tAt]
  have er : ((chain32.r : ℚ) : ℝ) = 17.15473 := by norm_num [chain32]
  rw [physicalSpectrum_eq_magic 1 (by omega)]
  exact (magic 1).gapGT_of_chainCertificate (n₀ := 32) (by norm_num) (by decide) (by norm_num)
    chain32_valid ⟨es, et, er⟩ hs ht hL hLe
```

In words:
- **Assumption 1 (`htab`).** Nine numbers lie inside nine intervals (Section 3).
- **Assumption 2 (`htrial`).** The 64-rung ladder has some eigenvalue below −1.15607·64.
- **Conclusion.** For every even L ≥ 32, the L-rung ladder has a unique lowest eigenvalue, and every other eigenvalue is more than log(17.15473)/(99/5) ≈ 0.14355 above it.

Only the statement matters; the proof body below `:= by` is checked by the kernel.

---

## 2. Definitions used in the conclusion (what "the ladder" and "gap" mean)

All of these are Lu's. They define his ladder, which his other ladder records also use.

### spinHalf
`Local/SpinHalfRotation.lean`, lines 23–25, Lu (existing library)

```lean
/-- The spin one-half matrices `Sˣ, Sʸ, Sᶻ`. -/
noncomputable def spinHalf : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1 / 2; 1 / 2, 0], !![0, -Complex.I / 2; Complex.I / 2, 0], !![1 / 2, 0; 0, -1 / 2]]
```

### legS
`Models/HeisenbergLadderPhysical.lean`, lines 26–28, Lu (existing library)

```lean
/-- The spin matrix `S_α` on leg `α.1` of a rung. -/
noncomputable def legS (α : Fin 2 × Fin 3) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  if α.1 = 0 then spinHalf α.2 ⊗ₖ 1 else 1 ⊗ₖ spinHalf α.2
```

### bondOp
`Ring/Hamiltonian.lean`, lines 99–104, Lu (existing library)

```lean
/-- The operator `B` on two sites `j, k` of a ring of `L` sites, acting as the identity on all
other sites. The entries may lie in any type with a zero (`ℂ` for Hamiltonians, `ℤ` for the
integer matrices of the seed computations). -/
def bondOp {R : Type*} [Zero R] {L : ℕ} (j k : Fin L) (B : Matrix (d × d) (d × d) R) :
    Matrix (Fin L → d) (Fin L → d) R :=
  of fun σ τ ↦ if ∀ i, i ≠ j → i ≠ k → σ i = τ i then B (σ j, σ k) (τ j, τ k) else 0
```

### siteOp
`Ring/Hamiltonian.lean`, lines 106–108, Lu (existing library)

```lean
/-- The operator `A` on the site `j` of a ring of `L` sites, acting as the identity elsewhere. -/
def siteOp {L : ℕ} (j : Fin L) (A : Matrix d d ℂ) : Matrix (Fin L → d) (Fin L → d) ℂ :=
  piTensor fun i ↦ if i = j then A else 1
```

### physicalHamiltonian
`Models/HeisenbergLadderPhysical.lean`, lines 30–34, Lu (existing library)

```lean
/-- The physical ladder: leg exchanges `∑_α legS α ⊗ legS α` and rung exchange `J⊥ S · S`. -/
noncomputable def physicalHamiltonian (Jperp : ℝ) (L : ℕ) :
    Matrix (Fin L → Fin 2 × Fin 2) (Fin L → Fin 2 × Fin 2) ℂ :=
  ∑ j : Fin L, ∑ α, bondOp j (finRotate L j) (legS α ⊗ₖ legS α) +
    ∑ j : Fin L, siteOp j ((Jperp : ℂ) • ∑ k, spinHalf k ⊗ₖ spinHalf k)
```

### physicalSpectrum
`Models/HeisenbergLadderPhysical.lean`, lines 56–58, Lu (existing library)

```lean
/-- The spectrum of the physical ladder with multiplicity. -/
noncomputable def physicalSpectrum (Jperp : ℝ) (L : ℕ) : (Fin L → Fin 2 × Fin 2) → ℝ :=
  (physicalHamiltonian_isHermitian Jperp L).eigenvalues
```

### GapGT
`PurityCriterion.lean`, lines 340–343, Lu (existing library)

```lean
/-- The spectrum `e` has a nondegenerate lowest level `e m₀` and every other level lies more than
`c` above it. For ordered eigenvalues `E₀ ≤ E₁ ≤ ⋯` this is the gap bound `E₁ - E₀ > c`. -/
def GapGT {κ : Type*} (e : κ → ℝ) (c : ℝ) : Prop :=
  ∃ m₀, ∀ m, m ≠ m₀ → e m₀ + c < e m
```

Notes for reading:
- In `legS`, `α : Fin 2 × Fin 3` is a pair (leg, spin component). So `∑ α` in `physicalHamiltonian` runs over both legs and all three components. It couples each leg to the same leg on the next rung, with no cross-leg terms.
- `finRotate L j` is `j + 1 mod L`, so the ring is periodic.
- `physicalSpectrum` is the list of eigenvalues *with multiplicity*. It is indexed by basis states (4^L of them) and uses Mathlib's `IsHermitian.eigenvalues`. So `GapGT` also says the ground state is **unique**.
- The `1` in `physicalSpectrum 1 L` is J⊥ = 1, the isotropic point.

---

## 3. Definitions used in the assumptions

### 3a. Lu's generic pieces

### twistedRingHamiltonian
`Ring/Hamiltonian.lean`, lines 419–424, Lu (existing library)

```lean
/-- The ring Hamiltonian `∑ⱼ Bⱼ,ⱼ₊₁` on `L` sites whose closing bond `L - 1 → 0` carries `Bc`
in place of `B`. With `Bc` the bond conjugated by an on-site symmetry on one end, its Gibbs
trace is the twisted partition function `Tr (P e^{-βH_L})` of the untwisted ring. -/
def twistedRingHamiltonian {R : Type*} [AddCommMonoid R] (B Bc : Matrix (d × d) (d × d) R)
    (L : ℕ) : Matrix (Fin L → d) (Fin L → d) R :=
  ∑ j : Fin L, bondOp j (finRotate L j) (if j.val + 1 = L then Bc else B)
```

### siteSum
`Ring/Hamiltonian.lean`, lines 471–473, Lu (existing library)

```lean
/-- The sum `∑ⱼ Aⱼ` of a one-site operator over the `L` sites of a ring. -/
def siteSum (A : Matrix d d ℂ) (L : ℕ) : Matrix (Fin L → d) (Fin L → d) ℂ :=
  ∑ j : Fin L, siteOp j A
```

### gibbsTrace
`Ring/Hamiltonian.lean`, lines 389–393, Lu (existing library)

```lean
/-- The Gibbs trace `Re Tr e^{-βH}`: the partition function of the Hamiltonian `H` at inverse
temperature `β`. The real part is taken so that the value is a real number for every `H`; for
Hermitian `H` the trace is already real (`gibbsTrace_eq_sum`). -/
noncomputable def gibbsTrace (H : Matrix n n ℂ) (β : ℝ) : ℝ :=
  (trace (exp ((-(β : ℂ)) • H))).re
```

### shiftedTrace
`Seed/Limits.lean`, lines 58–59, Lu (existing library)

```lean
/-- The shifted trace `e^{-βκn} z`. -/
noncomputable def shiftedTrace (β κ : ℝ) (n : ℕ) (z : ℝ) : ℝ := exp (-(β * κ * n)) * z
```

### TraceBounds
`Seed/Scheme.lean`, lines 258–265, Lu (existing library)

```lean
/-- A table of optional lower and upper bounds on the `t + 1` traces at the lengths `lengths`. -/
structure TraceBounds (t : ℕ) where
  /-- The lengths of the table. -/
  lengths : List ℕ
  /-- Lower bounds on the traces. -/
  lo : Fin (t + 1) → ℕ → Option ℚ
  /-- Upper bounds on the traces. -/
  hi : Fin (t + 1) → ℕ → Option ℚ
```

### HoldsStrict
`Seed/Scheme.lean`, lines 282–285, Lu (existing library)

```lean
/-- Values `Z g n` obey the table strictly at every length. -/
def HoldsStrict (Z : Fin (t + 1) → ℕ → ℝ) : Prop :=
  ∀ n ∈ T.lengths, ∀ g (b : ℚ), (T.lo g n = some b → (b : ℝ) < Z g n) ∧
    (T.hi g n = some b → Z g n < b)
```

### cRot
`Heisenberg/SectorTransferC.lean`, lines 63–65, Lu (existing library)

```lean
/-- The rotation by `θ` about `z` with `cos θ = -1/2`, `sin θ = √3/2`, that is `θ = 2π/3`. -/
noncomputable def cRot : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1 / 2, -(√3 / 2), 0; √3 / 2, -1 / 2, 0; 0, 0, 1]
```

### 3b. NEW: the twisted ladder and the table (read these carefully)

### legRotExchange
`Models/HeisenbergLadderTwisted.lean`, lines 42–46, NEW (this PR)

```lean
/-- The leg exchange of a rung pair with the second rung rotated by `R`:
`∑_a ∑_{αβ} R_{αβ} S^α_a ⊗ S^β_a`. -/
noncomputable def legRotExchange (R : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  ∑ a : Fin 2, ∑ α, ∑ β, (R α β : ℂ) • (legS (a, α) ⊗ₖ legS (a, β))
```

### rungExchangeC
`Models/HeisenbergLadderTwisted.lean`, lines 48–50, NEW (this PR)

```lean
/-- The rung exchange `J⊥ S_1 · S_2`. -/
noncomputable def rungExchangeC (Jperp : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (Jperp : ℂ) • ∑ k, spinHalf k ⊗ₖ spinHalf k
```

### physicalTwisted
`Models/HeisenbergLadderTwisted.lean`, lines 52–55, NEW (this PR)

```lean
/-- **The physical ladder twisted by `R`** on its closing bond `L - 1 → 0`. -/
noncomputable def physicalTwisted (Jperp : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (L : ℕ) :
    Matrix (Fin L → Fin 2 × Fin 2) (Fin L → Fin 2 × Fin 2) ℂ :=
  twistedRingHamiltonian (legRotExchange 1) (legRotExchange R) L + siteSum (rungExchangeC Jperp) L
```

### physicalTwistedZ
`Models/HeisenbergLadderTwisted.lean`, lines 57–60, NEW (this PR)

```lean
/-- The twisted partition function `Z_L(β, R) = Re Tr e^{-β H_L(R)}`. -/
noncomputable def physicalTwistedZ (Jperp : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (L : ℕ) (β : ℝ) :
    ℝ :=
  gibbsTrace (physicalTwisted Jperp R L) β
```

### pRot
`Models/HeisenbergLadderTwisted.lean`, lines 62–63, NEW (this PR)

```lean
/-- The `π` rotation about `z`. -/
def pRot : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 0, 0; 0, -1, 0; 0, 0, 1]
```

### ladderTraces
`Models/HeisenbergLadderSeed.lean`, lines 106–109, NEW (this PR)

```lean
/-- The three traces: the physical ladder twisted by `1`, `P = π` about `z`, `C = 2π/3` about
`z`. -/
noncomputable def ladderTraces : Fin 3 → ℕ → ℝ → ℝ :=
  ![physicalTwistedZ 1 1, physicalTwistedZ 1 pRot, physicalTwistedZ 1 cRot]
```

### tableLoRows
`Models/HeisenbergLadderSeed.lean`, lines 42–46, NEW (this PR)

```lean
/-- Lower ends of the table: rows `n = 4, 6, 8`, columns the twists `1, P, C`. -/
def tableLoRows : List (List ℚ) :=
  [[8621556135595e-12, 397948416009e-12, 1017052845332e-12],
   [2335272307598e-12, 721572267055e-12, 1002273259288e-12],
   [1474142006175e-12, 875509733307e-12, 1005841543387e-12]]
```

### tableHiRows
`Models/HeisenbergLadderSeed.lean`, lines 48–52, NEW (this PR)

```lean
/-- Upper ends of the table. -/
def tableHiRows : List (List ℚ) :=
  [[8621556135652e-12, 397948416018e-12, 1017052845352e-12],
   [2335272307929e-12, 721572267742e-12, 1002273260236e-12],
   [1474142021462e-12, 875509826141e-12, 1005841649411e-12]]
```

### tableAt
`Models/HeisenbergLadderSeed.lean`, lines 54–56, NEW (this PR)

```lean
/-- A table entry at a length `n ∈ {4, 6, 8}`. -/
def tableAt (rows : List (List ℚ)) (g : Fin 3) (n : ℕ) : Option ℚ :=
  if n ∈ [4, 6, 8] then some ((rows.getD ((n - 4) / 2) []).getD g 0) else none
```

### ladderTable
`Models/HeisenbergLadderSeed.lean`, lines 58–62, NEW (this PR)

```lean
/-- The table of shifted traces at `b₀ = 11`. -/
def ladderTable : TraceBounds 2 where
  lengths := [4, 6, 8]
  lo := tableAt tableLoRows
  hi := tableAt tableHiRows
```

### LadderTable
`Models/HeisenbergLadderSeed.lean`, lines 111–114, NEW (this PR)

```lean
/-- **The trace table.** The shifted traces `e^{-11 a n} Z_n(11, R)`, `a = 115607/100000`, of the
physical ladder twisted by `R = 1, P, C` lie strictly between the table ends at `n = 4, 6, 8`. -/
def LadderTable : Prop :=
  ladderTable.HoldsStrict fun g n ↦ shiftedTrace 11 (115607 / 100000) n (ladderTraces g n 11)
```

What `LadderTable` says, unpacked:
- **The nine statements.** For n ∈ {4, 6, 8} and R ∈ {1, pRot, cRot}:

  `lo(n,R) < exp(−11 · 1.15607 · n) · Re Tr exp(−11 · physicalTwisted 1 R n) < hi(n,R)`

  where `lo` and `hi` are the 12-digit numbers in `tableLoRows` and `tableHiRows`.
- **Reading the table.** The rows are n = 4, 6, 8. The columns are R = 1, P, C.
- **R = 1.** `physicalTwisted 1 1 n` is just Lu's ladder on n rungs. `legRotExchange 1` is the ordinary leg exchange, the same terms as in `physicalHamiltonian`.
- **What to check.** Does `physicalTwisted` really put the rotation R on exactly one bond, the closing bond from rung n−1 to rung 0? `twistedRingHamiltonian` swaps in `Bc` only when `j.val + 1 = L`.

---

## 4. How to confirm the proof is valid (no trust in me needed)

Build CertifiedGaps with the patch applied, as in [README.md](README.md#formal-proof-and-second-implementation-certifiedgaps); after the merge, Lu's repository alone suffices:
```
git clone https://github.com/LionSR/CertifiedGaps && cd CertifiedGaps
git checkout 52ddcdc
git am /path/to/heisenberg-ladder-gap/certifiedgaps/patches/*.patch
lake exe cache get
lake build CertifiedGaps.Models.HeisenbergLadderGap
```
Then make a file `Check.lean` containing:
```lean
import CertifiedGaps
#check @CertifiedGaps.HeisenbergLadder.Magic.gap_of_inputs
#print axioms CertifiedGaps.HeisenbergLadder.Magic.gap_of_inputs
```
Run `lake env lean Check.lean`. The axioms line must list only `propext`, `Classical.choice` and `Quot.sound`. Those are Lean's standard axioms, and the list contains no `sorryAx` and no `Lean.ofReduceBool`.

---

## 5. What Lean does NOT check (trusted)

| Item | Who computes it | Trusted if Lu is trusted? |
|---|---|---|
| 3 table entries with R = 1 (n = 4, 6, 8) | Lu's ladder model + Lu's `verified_ring_spectrum` | **Yes** |
| 6 table entries with R = P, C | **our** `TwistedLadder.jl` (gauge change + symmetry blocks) + Lu's `verified_eigen` | **No**: our block builder and the gauge change. Cross-checked: n = 4, 6 against Lean's matrix built directly; exact moment identities; an independent Python implementation |
| summing and rounding into the table | **our** `IsotropicLadder.jl` (~60 lines) | **No** (also reproduced by Python) |
| `htrial` (64-rung eigenvalue) | **our** `TrialEnergy.jl` (Arb) + the textbook fact "an eigenvalue ≤ any Rayleigh quotient" | **No**: cross-checked against the literal vector at L = 4, 6; independent Python implementation |

---

## Appendix: the leaderboard record (Lu's standard form)

### Record Jperp_1
`leaderboard/Leaderboard/Records/HeisenbergLadder.lean`, lines 46–52, NEW (this PR; the file is Lu's, this theorem is added)

```lean
/-- The two-leg spin-½ Heisenberg ladder at the isotropic point `J⊥ = 1`
(moment-and-trial seed `(32, 99/5)`, `models/heisenberg_ladder_isotropic`). The seed itself is
proved from finite inputs in `CertifiedGaps.HeisenbergLadder.Magic.gap_of_inputs`. -/
theorem Jperp_1 :
    Record.Seeded (physicalSpectrum 1) 32 1715473e-5 (99 / 5) 32 1129392e-8 2109618e-8 :=
  RPRing.seeded (model 1) _ Chains.HeisenbergLadder.Jperp_1_valid
    |>.congr (by decide) fun _ _ hLe ↦ (physicalSpectrum_eq _ hLe).symm
```

### Seeded
`leaderboard/Leaderboard/Record.lean`, lines 53–57, Lu (existing library)

```lean
/-- **A seeded record.** `log r / β > 0`, and if `P_s(n₀, β) ≥ 1 - s` and `P_τ(2n₀, β) ≥ 1 - t`,
then `Δ_L > log r / β` for every even `L ≥ L₀`. -/
def Seeded {d : Type*} [Fintype d] [DecidableEq d] (spectrum : (L : ℕ) → (Fin L → d) → ℝ)
    (L₀ : ℕ) (r β : ℚ) (n₀ : ℕ) (s t : ℚ) : Prop :=
  PositiveBound r β ∧ (SeedBounds spectrum n₀ β s t → UniformGap spectrum L₀ r β)
```

This is a weaker form, the same form as Lu's other records. It assumes the seed bounds (`SeedBounds`) instead of deriving them. `gap_of_inputs` in Section 1 is the stronger statement: it derives them from the table and the trial energy.
