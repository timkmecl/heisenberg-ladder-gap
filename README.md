# A uniform spectral gap for the isotropic two-leg spin-½ Heisenberg ladder

**Tim Kmecl**, 2026

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24870932.svg)](https://doi.org/10.5281/zenodo.24870932)

For the periodic two-leg spin-½ Heisenberg ladder with equal leg and rung couplings,

$$H_L=\sum_{j=1}^{L}\Bigl(\mathbf S_{1,j}\cdot\mathbf S_{2,j}+\sum_{a=1,2}\mathbf S_{a,j}\cdot\mathbf S_{a,j+1}\Bigr),\qquad \mathbf S_{a,L+1}=\mathbf S_{a,1},$$

we prove:

> **Theorem.** For every even number of rungs $L\ge 32$ the ground state of $H_L$ is unique and the spectral gap satisfies
> $$\gamma_L>\frac{\log 17.15473}{99/5}>0.1435 .$$

The numerical value of the gap is $0.502(5)$ (Greven, Birgeneau and Wiese, PRL 77, 1865, 1996). Before this work, uniform gap certificates for this ladder existed only at rung couplings $J_\perp\ge 2.488$.

The paper is [`paper/ladder_gap.pdf`](paper/ladder_gap.pdf).

## How the proof works

The proof is computer-assisted and has three layers:

1. **Analysis (paper).** A spatial transfer operator for the ladder, its decomposition into three symmetry sectors, a purity bootstrap with a rational doubling chain, and a seed proposition. The seed turns twisted partition functions of rings with 4, 6 and 8 rungs, together with one trial state, into two purity estimates at 32 and 64 rungs. Every step is proved in the paper. It adapts the spin-one argument of OpenAI's preprint *The periodic spin-one Haldane gap* (2026) and the doubling chain of S. Lu's [CertifiedGaps](https://github.com/LionSR/CertifiedGaps).
2. **Ten numbers (two independent implementations).** The nine shifted traces $e^{-11an}\,\mathrm{Tr}\,e^{-11H_n(R)}$, for $n=4,6,8$ rungs and closing-bond rotations $R\in\{1,R_z(\pi),R_z(2\pi/3)\}$, and one trial-state energy $E_0(64)<-64a$, with $a=115607/100000$. They are computed with rigorous error control twice, by unrelated code:
   - in Python with Arb ball arithmetic ([`python/`](python/));
   - in Julia inside CertifiedGaps, with that repository's verified-eigenvalue pipeline ([`certifiedgaps/julia/`](certifiedgaps/julia/)).
3. **Formal proof (Lean 4).** The theorem `CertifiedGaps.HeisenbergLadder.Magic.gap_of_inputs` derives the gap for all even $L\ge32$ from **only** those ten numbers. It covers the change of basis, the sector form of the twisted traces, the seed and the doubling chain ([`certifiedgaps/lean/`](certifiedgaps/lean/)). There is no `sorry`, and the only axioms are `propext`, `Classical.choice` and `Quot.sound`. A second theorem, `CertifiedGaps.HeisenbergLadder.Trial.gap_of_table_and_trial` (follow-up patch, not in the pull request), brings the trial state into Lean: it needs only the nine traces and one explicit integer inequality about the trial state's tensors, which [`python/check_trial_int.py`](python/check_trial_int.py) checks in exact arithmetic in about a minute. **[LEAN_STATEMENT.md](LEAN_STATEMENT.md)** lists, verbatim, the theorem and every definition its statement uses, marking which come from CertifiedGaps and which are new, and what stays outside Lean.

The trust that remains outside the Lean kernel is in the nine traces (and, for `gap_of_inputs`, the trial energy; for `gap_of_table_and_trial`, only the integer inequality). Each was computed by both implementations, and the Lean hypotheses use CertifiedGaps' existing definition of the ladder Hamiltonian.

## Repository layout

```
LEAN_STATEMENT.md the Lean theorem and its definitions, verbatim, with what is trusted
paper/            ladder_gap.tex, ladder_gap.pdf
python/           first implementation (Python + Arb)
  arb_enclose.py      rigorous enclosures of all eigenvalues of the twisted Hamiltonians, n = 4, 6, 8
  trial_energy.py     rigorous energy of the χ = 32 matrix-product trial state (itebd.py: the state, h2)
  check_table.py      checks that these enclosures lie inside the table of the Lean theorem
  check_trial_int.py  checks the Lean hypothesis TrialInequality in exact integers (reads the Lean data file)
  seed_exact.py       seed in ball arithmetic (first-draft seed (36, 22))
  lean_chain.py       rational doubling chain for a seed
  algebra_check.py    exact (sympy) check of the rung algebra and symmetry matrices
  transfer_check.py   numerical cross-checks of the twist conventions and sector moments (uses ed2.py)
data/
  arb_enclosures/     eigenvalue enclosures from arb_enclose.py (9 files)
  mps_chi32.npz       the trial state (exact double-precision tensors)
  mps_chi32_energy.json   trial energies per rung, L = 56 … 96
  certificate_J1.json     CertifiedGaps certificate: table, seed data, trial bound, gap
  final_seed_L36.json, lean_Jperp_1.*         first-draft seed (36, 22): γ_L > 0.1428 for L ≥ 36
  final_seed_L40_narrow.json, lean_Jperp_1_narrow.*   variant: γ_L > 0.1532 for L ≥ 40
certifiedgaps/    contribution to LionSR/CertifiedGaps
  patches/            the pull request: two commits against LionSR/CertifiedGaps@52ddcdc (authoritative)
  followup/           a third commit on top: the trial state in Lean (gap_of_table_and_trial), not in the pull request
  lean/               copies of the five Lean files (HeisenbergLadder{Magic,Sectors,Twisted,Seed,Gap}.lean)
  julia/              copy of the model directory code/models/heisenberg_ladder_isotropic
  CI.md               local run of that repository's CI on the patches
lean-compiled/    optional: discharges TrialInequality inside Lean by a compiled run (trusts the Lean compiler)
lean-stage3/      Stage 3: the trace table from nine integer totals (kernel-only reduction, compiled runs)
```

The files under `certifiedgaps/lean` and `certifiedgaps/julia` are copies for reading. They build and run only inside CertifiedGaps with the patches applied.

## Reproducing

### Formal proof and second implementation (CertifiedGaps)

You need Lean (via [elan](https://github.com/leanprover/elan)) and Julia 1.12.

```sh
git clone https://github.com/LionSR/CertifiedGaps && cd CertifiedGaps
git checkout 52ddcdc
git am /path/to/heisenberg-ladder-gap/certifiedgaps/patches/*.patch

lake exe cache get
lake build CertifiedGaps.Models.HeisenbergLadderGap CertifiedGaps.Models.HeisenbergLadderTrial Leaderboard   # the Lean proofs
OPENBLAS_NUM_THREADS=1 julia --project=code/julia -e 'using Pkg; Pkg.instantiate()'
OPENBLAS_NUM_THREADS=1 julia --project=code/julia \
    code/models/heisenberg_ladder_isotropic/check.jl --full            # ~5 min
```

`check.jl --full` recomputes the nine spectra and the trial energy. It checks every hypothesis of the seed in exact rationals, checks that the Lean seed file contains exactly the certified data, checks the exact moment identities $\mathrm{Tr}\,H=0$, $\mathrm{Tr}\,H^2=9n4^n/16$ on every spectrum, and cross-checks in floating point the table against Lean's twisted ladders built entry by entry at 4 and 6 rungs and the trial formula against the literal MPS vector at 4 and 6 rungs.

To see the statement and its axioms:

```lean
import CertifiedGaps.Models.HeisenbergLadderGap
#check @CertifiedGaps.HeisenbergLadder.Magic.gap_of_inputs
#print axioms CertifiedGaps.HeisenbergLadder.Magic.gap_of_inputs
```

### Optional: the trial inequality inside Lean

With the follow-up patch, two hypotheses remain, the trace table and `TrialInequality`. `lean-compiled/` proves the second one by a compiled run (`native_decide`). Every step of it is kernel-checked except the evaluation itself, so the trust adds the Lean compiler. That takes about 35 min on two cores. See `lean-compiled/README.md`.

### Stage 3: the trace table from integer totals

`lean-stage3/` proves the gap from two integer statements: nine totals of an integer Horner recursion of the twisted ladders, and the trial inequality. Everything in between, including that the totals enclose the table's traces, is kernel-checked (standard axioms only). The totals can be checked by `lean-stage3/totals.jl`, an independent integer program (about 1.5 h at 8 rungs), or inside Lean by nine compiled runs (`native_decide` on a precompiled copy of the evaluator, proved equal to the original). With `lean-compiled/` as well, `ladder_gap` in `lean-stage3/LadderStage3/Gap.lean` has no hypotheses; its only extra trust is the Lean compiler. The compiled runs take several hours, and the largest (8 rungs, twist C) needs a machine with more than 8 GB of RAM. See `lean-stage3/README.md`.

### First implementation (Python)

```sh
pip install -r requirements.txt
cd python
python3 check_table.py                       # the Python enclosures lie inside the Lean table
python3 algebra_check.py && python3 transfer_check.py
python3 trial_energy.py ../data/mps_chi32.npz 64
python3 seed_exact.py --prefix ../data/arb_enclosures/cert_arb_n \
        --a 115607/100000 --b0 11 --rho 2 --k 18 --out final_seed_L36.json
python3 lean_chain.py final_seed_L36.json Jperp_1
```

To recompute the enclosures, run `python3 arb_enclose.py 4`, `python3 arb_enclose.py 6`, and then `python3 arb_enclose.py 8 1`, `8 P` and `8 C` one at a time. The 8-rung runs take about 40 minutes and 3.3 GB of RAM each. `trial_energy.py` overwrites `mps_chi32_energy.json` in the directory of the `.npz` file with the lengths it was given.

## Status and provenance

- The proofs in the paper, the code and the text were produced with an AI assistant (Claude, Anthropic). They have been checked by independent AI audits, by two independent implementations of the computations, and by the Lean kernel for everything except the ten finite inputs.
- **No human specialist has reviewed the paper yet.**
- Credit: the bootstrap and initialization strategy come from OpenAI's preprint on the spin-one Haldane gap. The doubling chain, the Lean framework and the verified-spectrum pipeline come from S. Lu's CertifiedGaps. Both are cited in the paper; every statement taken from them is re-proved there.

## Citation

See [`CITATION.cff`](CITATION.cff). Please cite the archived version, [doi:10.5281/zenodo.24870932](https://doi.org/10.5281/zenodo.24870932), or the paper.

## License

Code and data are released under the MIT License ([`LICENSE`](LICENSE)). The paper (`paper/`) is released under CC BY 4.0. The files under `certifiedgaps/` are contributions to LionSR/CertifiedGaps and are licensed as in that repository (Apache 2.0).
