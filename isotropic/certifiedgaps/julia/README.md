# Two-leg spin-½ Heisenberg ladder at the isotropic point $`J_\perp = 1`$

**Result.** For the periodic two-leg spin-½ Heisenberg ladder with $`J_{\mathrm{leg}} = J_\perp = 1`$,
every even ring of $L \ge 32$ rungs has a unique ground state and a spectral gap

```math
\Delta_L > 0.143552016 \qquad (\text{Lean chain: } \log(17.15473)/(99/5) \ge 0.143549188).
```

The numerical gap is $0.502(5)$ (Greven, Birgeneau, Wiese, PRL 77, 1865 (1996)). The seeds of
four rungs used in [`heisenberg_ladder`](../heisenberg_ladder/) fail below
$`J_\perp \approx 2.488`$; this directory reaches $`J_\perp = 1`$ with a different seed.

**Lean.** Two theorems:

- `CertifiedGaps.HeisenbergLadder.Magic.gap_of_inputs` (`code/lean/CertifiedGaps/Models/HeisenbergLadder{Magic,Sectors,Twisted,Seed,Gap}.lean`):
  the gap for every even $L \ge 32$ from **only** (1) the nine trace enclosures `LadderTable` and
  (2) one eigenvalue of the physical $H_{64}$ below $-64a$. The magic-basis form of the ladder, the
  $A_4$ sector form of the twisted traces, the seed (the generic `LiftedSeed` with the data of
  `ladderSeed`, checked by `decide`) and the doubling chain are all proved. Axioms: `propext`,
  `Classical.choice`, `Quot.sound`.
- `Leaderboard.Records.HeisenbergLadder.Jperp_1` (`Record.Seeded`, seed $(32, 99/5)$), the
  leaderboard record, conditional on the two purity inequalities.

**Paper.** T. Kmecl, *A uniform spectral gap for the isotropic two-leg spin-½ Heisenberg
ladder* (2026), which proves every step in full. The seed adapts the moment-and-trial
initialization of the OpenAI spin-1 preprint (Prop. seed60).

## Method

The spacetime bootstrap with seed $`(n_0, \beta) = (32, 99/5)`$, in the form of Lean's
`LiftedSeed` ($q = 8$, $r = 2$, $k = qr = 16$, lift $\beta = (9/5)\,\beta_0$, $\beta_0 = 11$,
shift $a = 115607/100000$ per rung):

1. **Trace table.** Shifted traces $`e^{-\beta_0 a n}\,\mathrm{Tr}\, e^{-\beta_0 H_n(R)}`$ of the
   ladder whose closing bond is rotated by $R = 1$, $R_z(\pi)$, $R_z(2\pi/3)$, on $n = 4, 6, 8$
   rungs, enclosed, widened by $`5\cdot 10^{-9}`$ and rounded outward to 9 decimals. In the magic basis of a rung the spatial
   transfer matrix splits into three tetrahedral sectors $I, O, N$, whose moments are linear
   combinations of the nine traces (proved in Lean: `sectorApprox_ladderTraces`).
2. **Polynomial filters** $x^4 (x^2 - t)^2$ on the moments of orders 4, 6, 8 cap every spatial
   eigenvalue in each sector; capped masses at order 8 bound the moments of orders 16 and 64.
3. **Trial state**: a $\chi = 32$ uniform MPS with a two-rung cell gives
   $`E_0(64)/64 \le -1.1560852342467`$, i.e. $`E_0(64) < -64a`$, which forces a dominant spatial
   eigenvalue.
4. Dominance, the bootstrap of thresholds, and the defects
   $\varepsilon_{\mathrm s} = 0.01129392$, $\varepsilon_\tau = 0.02109618$; the gap is
   `certified_gap_bound(εₛ, εₜ, 99/5)`.

## What is rigorous

- **Spectra.** $R = 1$: `verified_ring_spectrum` of `HeisenbergLadder.ladder_model(1)` (core
  pipeline). Twists: `src/TwistedLadder.jl` moves the seam twist into a uniform gauge (every leg
  hopping carries $e^{i\theta/n}$; translation invariant), splits by total $S^z$, momentum and
  leg-exchange parity, encloses every block entry in interval arithmetic (`cospi`/`sinpi` of exact
  rationals, as in `ring_blocks`), and passes the Float64 center with an exact Frobenius bound on
  the entry errors to the core `verified_eigen`. **Trusted base:** the IEEE binary64 model of
  `VerifiedSpectra`, IntervalArithmetic.jl, the exact symmetry reduction, and the gauge identity
  between the seam twist (Lean's `physicalTwisted`) and the uniform gauge. Cross-checks: at
  $\theta = 0$ the twisted builder reproduces the core spectra; every spectrum satisfies the exact
  moment identities $\mathrm{Tr}\,H = 0$, $\mathrm{Tr}\,H^2 = 9n\,4^n/16$ (count, missing or
  duplicated blocks); `check.jl --full` builds Lean's seam-twisted Hamiltonians entry by entry at
  $n = 4, 6$ (no gauge change, no blocks) and finds their traces inside the table.
- **Trial energy.** `src/TrialEnergy.jl`: the tensors (`results/mps_A.f64`, `mps_B.f64`, raw
  little-endian doubles, SHA-256 in the certificate) are exact dyadic rationals, converted exactly
  to Arb balls (Nemo, 128 bits); transfer-matrix powers and traces in ball arithmetic. Both norm
  balls are checked positive.
- **Seed.** `src/LiftedSeedData.jl` checks every condition of the Lean `LiftedSeed.Valid` in exact
  rationals (Lean checks them again by `decide`); `check.jl` verifies that
  `Models/HeisenbergLadderSeed.lean` carries exactly the certified table and seed data.
- **RP and frame.** Reused exactly from [`heisenberg_ladder`](../heisenberg_ladder/) at
  $`J_\perp = 1`$ (`ladder_rp`, `check_frame`).

## Reproduce

```sh
OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/heisenberg_ladder_isotropic/check.jl          # ~20 s
OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/heisenberg_ladder_isotropic/check.jl --full   # ~5 min
OPENBLAS_NUM_THREADS=1 julia --project=code/julia code/models/heisenberg_ladder_isotropic/certify.jl        # ~2.5 min
lake build CertifiedGaps.Models.HeisenbergLadderGap
```

The fast check re-derives the hashes, RP and frame identities, the seed from the stored table, the
gap, and the Lean data. `--full` recomputes the nine spectra and the trial energy and requires each
fresh enclosure strictly inside its table interval; it then checks the table against Lean's twisted
ladders built densely at $n = 4, 6$ and the trial formula against the literal MPS vector (built
from the tensors and multiplied by Lean's ladder) at $L = 4, 6$, both in floating point.

## Files

- `src/IsotropicLadder.jl`: parameters, `produce`, `check`.
- `src/TwistedLadder.jl`, `src/TrialEnergy.jl`, `src/LiftedSeedData.jl`: the three steps above.
- `results/certificate_J1.json`: table, raw enclosures, trial bound, seed data, defects, gap
  bound, the Lean data lines and source hashes.
