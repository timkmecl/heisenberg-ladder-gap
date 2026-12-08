## Summary

New record for the periodic two-leg spin-½ Heisenberg ladder at the isotropic point J⊥ = J = 1:
certified gap > 0.143552016 for every even ring length L ≥ 32 rungs, with a Lean 4 record
(r = 17.15473, β = 99/5, L0 = 32, gap > 0.143549188). The numerical gap is about 0.502.

- **Model directory** `code/models/heisenberg_ladder_isotropic/`. The seed (n0, β0) = (32, 99/5)
  has the form of the Lean `LiftedSeed`. It uses two inputs:
  - **Trace table.** Nine shifted traces of the twisted ladders H_n(R), for n = 4, 6, 8 and
    R = 1, R_z(π), R_z(2π/3), at b0 = 11. For R = 1 they come from the existing ladder model
    and `verified_ring_spectrum`. For the two twists they come from a uniform-gauge block builder
    and `verified_eigen`.
  - **Trial bound.** E0(64)/64 < −1.15607, from a χ = 32 MPS, evaluated in Arb ball arithmetic.
  - The table entries are the enclosures widened by 5·10⁻⁹ and rounded outward to 9 decimals.
    The margin leaves room for a later, independent enclosure (an integer computation in Lean)
    to land inside the same table. It does not change the seed's defects or the gap.
- **Lean** (`Models/HeisenbergLadder{Magic,Sectors,Twisted,Seed,Gap}.lean`). The physical ladder,
  in a real "magic" basis, is an `RPRing` with an A4 sector scheme. The twisted physical ladders
  are the sign- and cycle-twisted magic rings. Besides the seeded record,
  `HeisenbergLadder.Magic.gap_of_inputs` proves `GapGT (physicalSpectrum 1 L) (log 17.15473 / (99/5))`
  for even L ≥ 32 from the nine table entries and the trial eigenvalue alone. It uses only the
  standard axioms.
- **Sanity lemmas** (second commit). `Models/HeisenbergLadderSanity.lean` proves facts about `physicalHamiltonian` that a reader can check by hand: the singlet and triplet spectrum of the rung term, that leg bonds couple each leg only to itself, the diagonal entries (classical energy with the right neighbours, signs and J⊥), and the all-up eigenvalue (2 + J⊥) L / 4.
- **Statement sheet:** [LEAN_STATEMENT.md](https://github.com/timkmecl/heisenberg-ladder-gap/blob/main/LEAN_STATEMENT.md) lists `gap_of_inputs` and every definition its statement uses, verbatim, marking which are existing library definitions and which are new in this PR (Section 6 covers the sanity lemmas).
- **Paper:** T. Kmecl, *A uniform spectral gap for the isotropic two-leg spin-½ Heisenberg ladder*
  (2026), https://github.com/timkmecl/heisenberg-ladder-gap, archived at
  https://doi.org/10.5281/zenodo.24870932

## Checklist for a new or improved record

- [x] Row `ladder-Jperp-1` added in `home_page/_data/records.yml`
- [x] `julia --project=code/tools/leaderboard code/tools/leaderboard/check_records.jl` passes
- [x] Tier claimed: `certified` (Computer-certified bound), with the Lean record shown alongside it,
      as for the other ladder rows
- [x] Computer certificate: `code/models/heisenberg_ladder_isotropic/` follows `AGENTS.md`,
      `results/certificate_J1.json` is committed, and `check.jl` passes
      (run time: about 20 s; `--full` about 5 min)
- [x] Lean record `Leaderboard.Records.HeisenbergLadder.Jperp_1`: its `L0`, `r` and `beta` match
      the YAML row (the validator test fixture is regenerated)
- [x] Root `README.md` summary table updated

Locally, every CI job passes on this branch:
- `lake build` (`CertifiedGaps` and `Leaderboard`)
- `leaderboard_audit`
- `leanchecker` on the new modules, and `#print axioms` (standard axioms only)
- `check_records.jl` with `--lean-records`
- the validator's `Pkg.test()`
- `check.jl` and `check.jl --full`

The second commit adds only a Lean file (and its import), so the Julia and data checks are
unchanged by it.

## For reviewers

- **Trusted base, beyond the existing core.**
  - For both the leaderboard number and the Lean theorems: the twisted block builder
    `src/TwistedLadder.jl` (an exact symmetry reduction plus a gauge change, which is not
    formalized) and about 60 lines of `src/IsotropicLadder.jl` that sum and round the traces into
    the table.
  - The Arb trial evaluation `src/TrialEnergy.jl` (one energy per rung on 64 rungs).
- **Cross-checks** run by `check.jl --full`:
  - at θ = 0, the twisted builder reproduces the core spectra;
  - every spectrum satisfies Tr H = 0 and Tr H² = 9n·4ⁿ/16 exactly;
  - Lean's `physicalTwisted`, built entry by entry at n = 4 and 6 (no gauge change, no blocks),
    gives traces inside the table;
  - the trial formula agrees with the literal MPS vector at L = 4 and 6.
- **Independent second implementation.** A Python/Arb implementation reproduces all nine table
  entries and the trial energy; see the paper repository.
- **`pr:` field.** The `pr:` field of the row is `null`; I'll set it to this PR's number.

Most of the code and the Lean proofs were written with AI assistance (Claude). I have reviewed
the statements, and all checks above are machine-run.
