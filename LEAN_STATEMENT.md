# What the Lean proof says: verbatim, for checking

Sections 1–9 are about Theorem 1.1 (J⊥ = 1); Section 10 is the ray (Theorem 1.2, `ray/lean`).

Everything in Sections 1–9 is copied from the Lean files of CertifiedGaps with the patch in [`certifiedgaps/patches/`](isotropic/certifiedgaps/patches/) applied.
- **Lu (existing library)** means the definition was already in Lu's repository before our work and is used by his other records. If you trust Lu's library, you can skip reading these; if you do not, Section 6 lists lemmas that check his ladder definition against hand-checkable facts.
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
  [[862155613e-8, 397948411e-9, 101705284e-8],
   [2335272302e-9, 721572262e-9, 1002273254e-9],
   [1474142001e-9, 875509728e-9, 1005841538e-9]]
```

### tableHiRows
`Models/HeisenbergLadderSeed.lean`, lines 48–52, NEW (this PR)

```lean
/-- Upper ends of the table. -/
def tableHiRows : List (List ℚ) :=
  [[8621556141e-9, 397948422e-9, 1017052851e-9],
   [2335272313e-9, 721572273e-9, 1002273266e-9],
   [1474142027e-9, 875509832e-9, 1005841655e-9]]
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

  where `lo` and `hi` are the 9-digit numbers in `tableLoRows` and `tableHiRows`.
- **Reading the table.** The rows are n = 4, 6, 8. The columns are R = 1, P, C.
- **R = 1.** `physicalTwisted 1 1 n` is just Lu's ladder on n rungs. `legRotExchange 1` is the ordinary leg exchange, the same terms as in `physicalHamiltonian`.
- **What to check.** Does `physicalTwisted` really put the rotation R on exactly one bond, the closing bond from rung n−1 to rung 0? `twistedRingHamiltonian` swaps in `Bc` only when `j.val + 1 = L`.

---

## 4. How to confirm the proof is valid (no trust in me needed)

Build CertifiedGaps with the patch applied, as in [isotropic/README.md](isotropic/README.md#formal-proof-and-second-implementation-certifiedgaps); after the merge, Lu's repository alone suffices:
```
git clone https://github.com/LionSR/CertifiedGaps && cd CertifiedGaps
git checkout 52ddcdc
git am /path/to/heisenberg-ladder-gap/isotropic/certifiedgaps/patches/*.patch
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

This is for `gap_of_inputs`. For `ladder_gap` (§9) none of it is trusted; only the Lean compiler is.

| Item | Who computes it | Trusted if Lu is trusted? |
|---|---|---|
| 3 table entries with R = 1 (n = 4, 6, 8) | Lu's ladder model + Lu's `verified_ring_spectrum` | **Yes** |
| 6 table entries with R = P, C | **our** `TwistedLadder.jl` (gauge change + symmetry blocks) + Lu's `verified_eigen` | **No**: our block builder and the gauge change. Cross-checked: n = 4, 6 against Lean's matrix built directly; exact moment identities; an independent Python implementation |
| summing and rounding into the table | **our** `IsotropicLadder.jl` (~60 lines) | **No** (also reproduced by Python) |
| `htrial` (64-rung eigenvalue) | for `gap_of_inputs`: **our** `TrialEnergy.jl` (Arb) + the variational principle. For `gap_of_table_and_trial` (Section 7): nothing but one explicit integer inequality, which `python/check_trial_int.py` checks exactly | For `gap_of_table_and_trial`: **nothing to trust** beyond that integer check |

---

## 6. Sanity lemmas on the definition (NEW, optional reading)

If you do not want to trust that `physicalHamiltonian` (Section 2) is the ladder you think it is, these lemmas in
`Models/HeisenbergLadderSanity.lean` check it against facts you can verify by hand. They are proved about the
definition itself, by the same kernel, with only the standard axioms. Rung states are `(spin on leg 0, spin on leg 1)`,
`0 = ↑`, `1 = ↓`.

- `spinExchange_apply` and the eigenvector lemmas: the rung matrix `∑ k, spinHalf k ⊗ₖ spinHalf k` is the textbook
  `S · S`, with eigenvalue `-3/4` on the singlet and `1/4` on the three triplet states (`↑↑`, `↑↓ + ↓↑`, `↓↓`).
- `legBond_apply`: the leg bond couples the leg-0 spins of neighbouring rungs and the leg-1 spins of neighbouring
  rungs, and nothing across legs.
- `physicalHamiltonian_diag`: every diagonal entry is the classical energy, with the right neighbours
  (`finRotate L j = j + 1 mod L`), signs and rung strength `Jperp`.
- `physicalHamiltonian_allUp`: the all-up state is an eigenvector with energy `(2 + Jperp) L / 4`.

A wrong sign, a missing bond, a cross-leg coupling or a wrong rung strength would make one of these false.

```lean
/-- `sᶻ` of one spin: `½` for `↑ = 0`, `-½` for `↓ = 1`. -/
noncomputable def sz (s : Fin 2) : ℂ := if s = 0 then 1 / 2 else -1 / 2

/-- `S · S` of two spins ½, as the matrix in the ladder's definition. -/
noncomputable def spinExchange : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ k, spinHalf k ⊗ₖ spinHalf k

/-- **The entries of `S · S`**: diagonal `sᶻ sᶻ`, `½` between `↑↓` and `↓↑`, zero elsewhere. -/
theorem spinExchange_apply (p q : Fin 2 × Fin 2) :
    spinExchange p q = if p = q then sz p.1 * sz p.2 else if q = (p.2, p.1) then 1 / 2 else 0

/-- The singlet `(↑↓ - ↓↑)/√2` (unnormalized). -/
def singlet : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0

theorem spinExchange_singlet : spinExchange *ᵥ singlet = (-3 / 4 : ℂ) • singlet

theorem spinExchange_triplet_up : spinExchange *ᵥ tripletUp = (1 / 4 : ℂ) • tripletUp

/-- `[x = y]` as a complex number. -/
def kd {X : Type*} [DecidableEq X] (x y : X) : ℂ := if x = y then 1 else 0

/-- **The leg bond couples each leg only to itself**: between rungs `r → t` and `s → u`, the
operator `∑_α legS α ⊗ legS α` is `S · S` on the leg-0 spins (identity on leg 1) plus `S · S` on the
leg-1 spins (identity on leg 0). -/
theorem legBond_apply (r s t u : Fin 2 × Fin 2) :
    (∑ α, legS α ⊗ₖ legS α) (r, s) (t, u) =
      spinExchange (r.1, s.1) (t.1, u.1) * (kd r.2 t.2 * kd s.2 u.2) +
        kd r.1 t.1 * kd s.1 u.1 * spinExchange (r.2, s.2) (t.2, u.2)

/-- **Diagonal entries**: at a product state `σ` the ladder's energy is the classical one, with
each leg spin coupled to the same leg on the next rung and the two spins of a rung coupled by
`Jperp`. -/
theorem physicalHamiltonian_diag (Jperp : ℝ) (L : ℕ) (σ : Fin L → Fin 2 × Fin 2) :
    physicalHamiltonian Jperp L σ σ =
      ∑ j : Fin L, (sz (σ j).1 * sz (σ (finRotate L j)).1 +
          sz (σ j).2 * sz (σ (finRotate L j)).2) +
        (Jperp : ℂ) * ∑ j : Fin L, sz (σ j).1 * sz (σ j).2

/-- The configuration with every spin up. -/
def upConfig (L : ℕ) : Fin L → Fin 2 × Fin 2 := fun _ ↦ (0, 0)

/-- The product state with every spin up. -/
def allUp (L : ℕ) : (Fin L → Fin 2 × Fin 2) → ℂ := fun σ ↦ if σ = upConfig L then 1 else 0

/-- **The all-up state is an eigenvector** with energy `(2 + Jperp) L / 4`: `L` bonds per leg on
two legs at `¼` each, and `L` rungs at `Jperp / 4` each. -/
theorem physicalHamiltonian_allUp (Jperp : ℝ) (L : ℕ) :
    physicalHamiltonian Jperp L *ᵥ allUp L = ((2 + Jperp) * L / 4 : ℂ) • allUp L
```

---

## 7. The trial state inside Lean (follow-up patch 0003, not in the pull request)

`Models/HeisenbergLadderTrial.lean` replaces the assumption `htrial` (an eigenvalue of the 64-rung ladder below
−64a) by one inequality between two integers, `TrialInequality`. Lean proves, kernel-checked with standard axioms
only, that this inequality implies `htrial`: it blocks two rungs into a cell, shows the ladder is then a ring of cells
with the integer bond `bondI / 4`, uses Lu's matrix-product energy formula and the variational principle. So the
theorem below depends on the trace table and one explicit integer statement, and not on `TrialEnergy.jl`.

The data file `Models/HeisenbergLadderTrialData.lean` holds the two tensors (32 × 4 × 32 each) of the trial state,
times 2¹² and rounded, as natural numbers with 8192 added.

**Check the inequality yourself** (about one minute, exact integers):
```
pip install python-flint
python3 isotropic/python/check_trial_int.py path/to/CertifiedGaps/code/lean/CertifiedGaps/Models/HeisenbergLadderTrialData.lean
```
It reads the numbers from the Lean file and builds `bondI` literally as below. Result: energy per rung
−1.15608450 < −1.15607, so `TrialInequality` holds.

You do **not** need to check that `bondI` or the tensors are "right": Lean proves that `TrialInequality`, whatever
the numbers, implies an eigenvalue of Lu's `physicalHamiltonian 1 64` below −64a. A wrong bond or bad tensors would
make the Lean proof fail or the inequality false, never the theorem wrong. What you check is only that the
inequality is true, which is what the script does (it would matter only if the script computed something other than
the Lean definitions, so it mirrors them line by line).

### Lu (existing library): the transfer matrix and the energy insertion

```lean
/-- The transfer matrix `T = ∑ₛ Aₛ ⊗ Aₛ` of a real matrix-product state. -/
def transfer (A : d → Matrix D D ℤ) : Matrix (D × D) (D × D) ℤ :=
  ∑ s, A s ⊗ₖ A s

/-- The two-site energy insertion `O = ∑ h(st; s't') (Aₛ Aₜ) ⊗ (Aₛ' Aₜ')` of the bond `h`, with
rows of `h` the output pair and columns the input pair. -/
def insertion (h : Matrix (d × d) (d × d) ℤ) (A : d → Matrix D D ℤ) :
    Matrix (D × D) (D × D) ℤ :=
  ∑ p : d × d, ∑ q : d × d, h p q • ((A p.1 * A p.2) ⊗ₖ (A q.1 * A q.2))
```

### NEW: the integer bond, the tensors and the inequality

```lean
/-- `2 sᶻ` of one spin. -/
def sgI (s : Fin 2) : ℤ := if s = 0 then 1 else -1

/-- `4 S · S` of two spins ½, as an integer matrix. -/
def exI (p q : Rung) : ℤ := if p = q then sgI p.1 * sgI p.2 else if q = (p.2, p.1) then 2 else 0

/-- `[x = y]` as an integer. -/
def kdI {X : Type*} [DecidableEq X] (x y : X) : ℤ := if x = y then 1 else 0

/-- `4 ×` the leg bond between rungs `r → t` and `s → u`. -/
def legI (r s t u : Rung) : ℤ :=
  exI (r.1, s.1) (t.1, u.1) * (kdI r.2 t.2 * kdI s.2 u.2) +
    kdI r.1 t.1 * kdI s.1 u.1 * exI (r.2, s.2) (t.2, u.2)

/-- `4 ×` the cell term. -/
def cellI (c e : Rung × Rung) : ℤ :=
  legI c.1 c.2 e.1 e.2 + exI c.1 e.1 * kdI c.2 e.2 + kdI c.1 e.1 * exI c.2 e.2

/-- `4 ×` the two-cell bond: the cell term on the first cell plus the leg bond between cells. -/
def bondI : Matrix ((Rung × Rung) × (Rung × Rung)) ((Rung × Rung) × (Rung × Rung)) ℤ :=
  of fun p q ↦ cellI p.1 q.1 * kdI p.2 q.2 +
    kdI p.1.1 q.1.1 * kdI p.2.2 q.2.2 * legI p.1.2 p.2.1 q.1.2 q.2.1

/-- The tensor `A s` (`32 × 32` integers) of the trial state. -/
def tensorA (r : Rung) : Matrix (Fin 32) (Fin 32) ℤ :=
  of fun a b ↦ ((rawA.getD (128 * (a : ℕ) + 32 * (2 * (r.1 : ℕ) + r.2) + b) 0 : ℕ) : ℤ) - 8192

/-- The tensor `B s` (`32 × 32` integers) of the trial state. -/
def tensorB (r : Rung) : Matrix (Fin 32) (Fin 32) ℤ :=
  of fun a b ↦ ((rawB.getD (128 * (a : ℕ) + 32 * (2 * (r.1 : ℕ) + r.2) + b) 0 : ℕ) : ℤ) - 8192

/-- The cell tensor `A r * B s` of the trial state on two rungs `(r, s)`. -/
def cellTensor (c : Rung × Rung) : Matrix (Fin 32) (Fin 32) ℤ := tensorA c.1 * tensorB c.2

/-- `Tr (T³⁰ O)`: `32 ×` this is `4 ×` the energy of the trial state on `64` rungs. -/
def trialU : ℤ := trace (MPS.transfer cellTensor ^ 30 * MPS.insertion bondI cellTensor)

/-- `Tr T³²`: the squared norm of the trial state on `64` rungs. -/
def trialV : ℤ := trace (MPS.transfer cellTensor ^ 32)

/-- **The trial inequality**: energy per rung `trialU / (8 trialV)` below `-115607/100000`. -/
def TrialInequality : Prop := 100000 * trialU < -924856 * trialV

/-- **Gap from the trace table and one integer inequality.** -/
theorem gap_of_table_and_trial (htab : Magic.LadderTable) (ht : TrialInequality) {L : ℕ}
    (hL : 32 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum 1 L) (Real.log 17.15473 / (99 / 5))
```

---

## 8. Optional: `TrialInequality` by a compiled run (`isotropic/lean/compiled-trial/`, not in the patches)

This lives outside CertifiedGaps, so the theorems there stay kernel-only.

```lean
-- LadderCompiled.lean (standard axioms only; the kernel checks it)
theorem trialInequality_of_check (h : LadderEval.check = true) : TrialInequality

-- LadderCompiledRun.lean
theorem trialInequality : TrialInequality :=
  trialInequality_of_check (by native_decide)

theorem gap_of_table (htab : Magic.LadderTable) {L : ℕ} (hL : 32 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum 1 L) (Real.log 17.15473 / (99 / 5))
```

`#print axioms gap_of_table` gives `propext`, `Classical.choice`, `Quot.sound` and `CertifiedGaps.LadderCompiled.trialInequality._native.native_decide.ax_1_1`. The last one is trusted. It says the compiled evaluation of `LadderEval.check` returned `true`.

**Trusted here:** the Lean compiler and runtime, for this one evaluation. The evaluator `LadderEval` itself needs no reading, because `trialInequality_of_check` proves that its arrays are the matrices of section 7. That includes its copy of the tensor data (`rawA_eq`, `rawB_eq`). With this, the only hypothesis left is `LadderTable`.

---

## 9. The whole theorem without hypotheses (`isotropic/lean/compiled-traces/` + `isotropic/lean/compiled-trial/`, not in the patches)

```lean
-- isotropic/lean/compiled-traces/LadderStage3/Gap.lean
theorem ladder_gap {L : ℕ} (hL : 32 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum 1 L) (Real.log 17.15473 / (99 / 5))
```

No hypotheses. The trace table `LadderTable` is proved from nine integer totals of Lu's packed Horner
recursion (kernel-checked reduction, `isotropic/lean/compiled-traces/README.md`), the totals are evaluated by compiled code
(`native_decide` on a precompiled, Mathlib-free copy of the evaluator, proved equal to the original), and the trial
inequality is §8. `#print axioms ladder_gap` (build of 8 Dec 2026, exit 0) lists `propext`, `Classical.choice`,
`Quot.sound` and ten `native_decide` axioms: `LadderCompiled.trialInequality` and the nine totals
`run_4_0` … `run_8_2`.

**Trusted here:** the Lean compiler and runtime, for those ten evaluations. Nothing in the table of §5 is trusted for
`ladder_gap`. A kernel-only check of the 8-rung totals is out of reach (an estimated 10⁹ kernel steps).

---

## 10. The ray J⊥ ≥ 1 (`ray/lean`, library `LadderRay`, not in the patches)

Built on a CertifiedGaps checkout with patches 0001–0002 (`ray/lean/setup.sh`). Axioms: `propext`,
`Classical.choice`, `Quot.sound`. The conclusion uses the same `physicalSpectrum` and `GapGT` as Section 2; the
hypothesis `RayInputs` is the only thing to read.

```lean
-- ray/lean/LadderRay/Final.lean
theorem ray_gap (h : RayInputs) {J : ℝ} (hJ : 1 ≤ J) {L : ℕ} (hL : 32 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum J L) (1134 / 10000) ∧
      (3 ≤ J → GapGT (physicalSpectrum J L) (54 / 1000 * J))

def RayInputs : Prop :=
  GridHolds gridData ∧ ∀ iv ∈ jIntervals ++ epsIntervals, TrialHolds iv.eLeg iv.eRung
```

`gridData` (`Grid.lean`, 531 entries) and `jIntervals`, `epsIntervals` (`Data.lean`, 33 + 16 intervals) are data
generated from `ray/certificate/ray_certificate.json`; only `eLeg`, `eRung` of the intervals enter the hypothesis.

```lean
-- ray/lean/LadderRay/IntervalTable.lean, Basic.lean
structure GridEntry where
  mode : Mode      -- .J (H_leg + x H_rung) or .eps (H_rung + x H_leg)
  x : ℚ
  b : ℚ
  n : ℕ
  g : Fin 3        -- twist index: 0 ↦ 1, 1 ↦ R_z(π), 2 ↦ R_z(2π/3)
  lo : ℚ
  hi : ℚ

def GridEntry.Holds (e : GridEntry) : Prop :=
  (e.lo : ℝ) ≤ logZ e.mode e.g e.n e.b e.x ∧ logZ e.mode e.g e.n e.b e.x ≤ e.hi

def GridHolds (D : List GridEntry) : Prop := ∀ e ∈ D, e.Holds

-- ray/lean/LadderRay/Model.lean, LogConvex.lean
noncomputable def twist : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := ![1, pRot, cRot]

noncomputable def Hleg (R : Matrix (Fin 3) (Fin 3) ℝ) (L : ℕ) :
    Matrix (Fin L → Fin 2 × Fin 2) (Fin L → Fin 2 × Fin 2) ℂ :=
  twistedRingHamiltonian (legRotExchange 1) (legRotExchange R) L

noncomputable def Hrung (L : ℕ) : Matrix (Fin L → Fin 2 × Fin 2) (Fin L → Fin 2 × Fin 2) ℂ :=
  siteSum (rungExchangeC 1) L

noncomputable def affineFamily (A B : Matrix n n ℂ) (x : ℝ) : Matrix n n ℂ := A + (x : ℂ) • B

noncomputable def family : Mode → Fin 3 → (L : ℕ) → ℝ →
    Matrix (Fin L → Fin 2 × Fin 2) (Fin L → Fin 2 × Fin 2) ℂ
  | .J, g, L, x => affineFamily (Hleg (twist g) L) (Hrung L) x
  | .eps, g, L, x => affineFamily (Hrung L) (Hleg (twist g) L) x

noncomputable def logZ (m : Mode) (g : Fin 3) (L : ℕ) (β x : ℝ) : ℝ :=
  log (gibbsTrace (family m g L x) β)

-- ray/lean/LadderRay/Interval.lean
def TrialHolds (eLeg eRung : ℚ) : Prop :=
  ∃ ψ : (Fin 64 → Fin 2 × Fin 2) → ℂ, ψ ≠ 0 ∧
    (star ψ ⬝ᵥ (Hleg 1 64 *ᵥ ψ)).re ≤ 64 * eLeg * (star ψ ⬝ᵥ ψ).re ∧
    (star ψ ⬝ᵥ (Hrung 64 *ᵥ ψ)).re ≤ 64 * eRung * (star ψ ⬝ᵥ ψ).re
```

`twistedRingHamiltonian`, `siteSum`, `gibbsTrace`, `cRot` are Lu's (Section 3a); `legRotExchange`, `rungExchangeC`,
`pRot` are the PR's (Section 3b). Lean proves `physicalTwisted J R L = Hleg R L + J • Hrung L`
(`physicalTwisted_eq`).

**Trusted (outside the kernel):** that each `GridEntry.Holds` and each `TrialHolds` is true. They come from the Julia
pipeline (`ray/pipeline`), and are recomputed independently by `ray/second` (Python + Arb). A dense check at 4 rungs
reproduces the enclosures from these exact Lean definitions, so the hypotheses are not vacuous.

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
