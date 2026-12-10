# The ray J⊥ ≥ 1 in Lean

`LadderRay/` formalizes Theorem 9.1 of the ray paper (uniform gap for all J⊥ ≥ 1) at the same level as
the CertifiedGaps PR for J⊥ = 1: the finite numerical inputs are hypotheses, and everything from them to
the gap is checked by the Lean kernel. The main theorem (`Final.lean`) uses only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`): no `sorry`, no `native_decide`.

```lean
theorem ray_gap (h : RayInputs) {J : ℝ} (hJ : 1 ≤ J) {L : ℕ} (hL : 32 ≤ L) (hLe : Even L) :
    GapGT (physicalSpectrum J L) (1134 / 10000) ∧
      (3 ≤ J → GapGT (physicalSpectrum J L) (54 / 1000 * J))
```

`physicalSpectrum J L` is the spectrum of the periodic ladder `H_L(J⊥)` of the PR
(`HeisenbergLadderPhysical`), and `GapGT e c` says that the ground state is nondegenerate and the gap
exceeds `c`.

## The hypotheses (`RayInputs`)

1. `GridHolds gridData`: 531 enclosures `lo ≤ log Tr e^{-b H_n(g; x)} ≤ hi` (`Grid.lean`), for
   `n = 4, 6, 8`, the twists `g = 1, P, C`, and the grid couplings of the certificate, with
   `H_n(g; x) = H_leg(g) + x H_rung` (J form) or `H_rung + x H_leg(g)` (ε form, including the grid points
   `ε = 0` and `ε = -1/50`). They come from verified spectra (`../pipeline/traces*.jl`).
2. For each of the 49 intervals, `TrialHolds e_leg e_rung`: a nonzero vector on 64 rungs with
   `Re⟨ψ, H_leg ψ⟩ ≤ 64 e_leg ‖ψ‖²` and `Re⟨ψ, H_rung ψ⟩ ≤ 64 e_rung ‖ψ‖²` (the interval's MPS, Arb,
   `../pipeline/trial_cert.jl`).

A dense check (`n = 4`, two grid points, all twists) confirms that these statements, with the Lean
definitions of the matrices, hold for the certificate's numbers (they are not vacuous).

## What the kernel checks

| File | Content | Lines |
|---|---|---|
| `LogConvex.lean` | `x ↦ log Tr e^{-β(A + xB)}` is convex for Hermitian `A, B` (Peierls/Jensen in the eigenbasis, log-sum-exp) | 208 |
| `Table.lean` | interval box from a convex function (chord, extended secants, weight `w`); rational bounds on `exp` (Taylor, degree 24, `Real.exp_bound`, outward rounding to `2⁻⁸⁰`) | 305 |
| `Model.lean` | `H_L(J⊥, R) = H_leg(R) + J⊥ H_rung`; the ε form `H_rung + ε H_leg = ε H(1/ε)` | 117 |
| `IntervalTable.lean` | grid enclosures ⇒ the interval table holds strictly for every `x` in the interval | 143 |
| `Seed.lean` | Lu's `LiftedSeed.purities` with a real shift `κ = a(x)`; Rayleigh quotient ⇒ eigenvalue | 129 |
| `Interval.lean` | per interval: gap in the J form, and `gap/ε` for `H(1/ε)` in the ε form | 229 |
| `Final.lean` | coverage of `[1, 3]` and `(0, 1/3]`, the theorem | 108 |
| `Basic.lean` | data types | 59 |
| `Data.lean`, `Grid.lean`, `ChecksJ.lean`, `ChecksEps.lean` | generated from `ray_certificate.json` by `gen_data.py`, `gen_checks.py` | 2979 |

The rational conditions of every interval (table check, Lu's `LiftedSeed.Valid` and
`ChainCertificate.Valid`, trial condition at both ends, the gap claim via `expHi`) are proved by one
`decide +kernel` per interval (`ChecksJ`, `ChecksEps`).

## Building

On a CertifiedGaps checkout at `52ddcdc` with `../../isotropic/certifiedgaps/patches/0001-0002` applied:

```sh
sh setup.sh /path/to/CertifiedGaps
cd /path/to/CertifiedGaps && lake exe cache get && lake build LadderRay.Final
```

Measured on a 2-core, 7 GB container (09 Dec 2026): the ray library alone builds in 3 min 13 s
(`build_log/`); on a fresh clone, including the CertifiedGaps modules it imports, 5 min 40 s. The two
check files take about 80 s and 55 s. Peak memory was below the 7 GB of the container.

The generated files are from certificate v2 (09 Dec 2026, tables widened by 10⁻¹²; `../pipeline/widen_tables.py`),
rebuilt with the same result (`build_log/build_2026-12-09_v2.log`).

`sh regen_check.sh ../certificate/ray_certificate.json` regenerates the four generated files and compares
them with the committed ones.
