# The isotropic ladder, J⊥ = 1 (Theorem 1.1)

> For every even number of rungs L ≥ 32, the ground state of H_L(1) is unique and
> γ_L > log(17.15473)/(99/5) > 0.1435.

This was published first, as Zenodo version 0.1.0 ([doi:10.5281/zenodo.24870933](https://doi.org/10.5281/zenodo.24870933)), with
the paper now archived in [`../paper/v1/`](../paper/v1/). It is also contributed to Lu's CertifiedGaps as pull request
[LionSR/CertifiedGaps#134](https://github.com/LionSR/CertifiedGaps/pull/134).

## Layout

```
python/            first implementation (Python + Arb)
  arb_enclose.py       rigorous enclosures of all eigenvalues of the twisted Hamiltonians, n = 4, 6, 8
  trial_energy.py      rigorous energy of the χ = 32 matrix-product trial state (itebd.py: the state, h2)
  check_table.py       checks that these enclosures lie inside the table of the Lean theorem
  check_trial_int.py   checks the Lean hypothesis TrialInequality in exact integers (reads the Lean data file)
  seed_exact.py        seed in ball arithmetic (first-draft seed (36, 22))
  lean_chain.py        rational doubling chain for a seed
  algebra_check.py     exact (sympy) check of the rung algebra and symmetry matrices
  transfer_check.py    numerical cross-checks of the twist conventions and sector moments (uses ed2.py)
data/
  arb_enclosures/      eigenvalue enclosures from arb_enclose.py (9 files)
  mps_chi32.npz        the trial state (exact double-precision tensors)
  mps_chi32_energy.json    trial energies per rung, L = 56 … 96
  certificate_J1.json      CertifiedGaps certificate: table, seed data, trial bound, gap
  final_seed_L36.json, lean_Jperp_1.*          first-draft seed (36, 22): γ_L > 0.1428 for L ≥ 36
  final_seed_L40_narrow.json, lean_Jperp_1_narrow.*    variant: γ_L > 0.1532 for L ≥ 40
certifiedgaps/     contribution to LionSR/CertifiedGaps (second implementation, Julia, and the Lean proof)
  patches/             the pull request (#134): three commits against LionSR/CertifiedGaps@52ddcdc (authoritative)
  followup/            a third commit on top: the trial state in Lean (gap_of_table_and_trial), not in the pull request
  lean/                copies of the Lean files (HeisenbergLadder{Magic,Sectors,Twisted,Seed,Gap,Trial}.lean)
  julia/               copy of the model directory code/models/heisenberg_ladder_isotropic
  CI.md                local run of that repository's CI on the patches
lean/
  compiled-trial/      the trial inequality inside Lean by a compiled run (trusts the Lean compiler)
  compiled-traces/     the trace table from nine integer totals (kernel-checked reduction, compiled runs);
                       with compiled-trial, the hypothesis-free theorem ladder_gap
```

The files under `certifiedgaps/lean` and `certifiedgaps/julia` are copies for reading. They build and run only inside
CertifiedGaps with the patches applied. [`../LEAN_STATEMENT.md`](../LEAN_STATEMENT.md) lists the Lean statements and
definitions verbatim.

## Reproducing

### Formal proof and second implementation (CertifiedGaps)

You need Lean (via [elan](https://github.com/leanprover/elan)) and Julia 1.12.

```sh
git clone https://github.com/LionSR/CertifiedGaps && cd CertifiedGaps
git checkout 52ddcdc
git am /path/to/heisenberg-ladder-gap/isotropic/certifiedgaps/patches/*.patch

lake exe cache get
lake build CertifiedGaps.Models.HeisenbergLadderGap CertifiedGaps.Models.HeisenbergLadderTrial Leaderboard   # the Lean proofs
OPENBLAS_NUM_THREADS=1 julia --project=code/julia -e 'using Pkg; Pkg.instantiate()'
OPENBLAS_NUM_THREADS=1 julia --project=code/julia \
    code/models/heisenberg_ladder_isotropic/check.jl --full            # ~5 min
```

`check.jl --full` recomputes the nine spectra and the trial energy. It checks every hypothesis of the seed in exact
rationals, checks that the Lean seed file contains exactly the certified data, checks the exact moment identities
Tr H = 0, Tr H² = 9n4ⁿ/16 on every spectrum, and cross-checks in floating point the table against Lean's twisted
ladders built entry by entry at 4 and 6 rungs and the trial formula against the literal MPS vector at 4 and 6 rungs.
(`HeisenbergLadderTrial` needs `followup/` applied as well.)

### The finite inputs inside Lean (optional)

* `lean/compiled-trial/` proves the trial inequality by a compiled run (`native_decide`): about 35 min on two cores.
* `lean/compiled-traces/` proves the gap from nine integer totals of an integer Horner recursion of the twisted
  ladders and the trial inequality; everything in between is kernel-checked. The totals can be checked by
  `lean/compiled-traces/totals.jl` (independent integer program, about 1.5 h at 8 rungs) or inside Lean by nine
  compiled runs. With `compiled-trial` as well, `ladder_gap` has no hypotheses; its only extra trust is the Lean
  compiler. The full build has been run end to end (exit 0; `#print axioms ladder_gap` = the standard three plus ten
  `native_decide` axioms): about 6 h on a 32 GB laptop, the largest run (8 rungs, twist C) 3 h 16 min and 13.9 GB.
  Logs: `lean/compiled-traces/build_logs_2026-12-08/`.

### First implementation (Python)

```sh
pip install -r ../requirements.txt
cd python
python3 check_table.py                       # the Python enclosures lie inside the Lean table
python3 algebra_check.py && python3 transfer_check.py
python3 trial_energy.py ../data/mps_chi32.npz 64
python3 seed_exact.py --prefix ../data/arb_enclosures/cert_arb_n \
        --a 115607/100000 --b0 11 --rho 2 --k 18 --out final_seed_L36.json
python3 lean_chain.py final_seed_L36.json Jperp_1
```

To recompute the enclosures, run `python3 arb_enclose.py 4`, `python3 arb_enclose.py 6`, and then
`python3 arb_enclose.py 8 1`, `8 P` and `8 C` one at a time. The 8-rung runs take about 40 minutes and 3.3 GB of RAM
each. `trial_energy.py` overwrites `mps_chi32_energy.json` in the directory of the `.npz` file with the lengths it was
given.
