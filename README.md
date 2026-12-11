# A uniform spectral gap for the two-leg spin-½ Heisenberg ladder from the isotropic point to strong rung coupling

**Tim Kmecl**, 2026

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24870932.svg)](https://doi.org/10.5281/zenodo.24870932)

For the periodic two-leg spin-½ Heisenberg ladder with rung coupling J⊥ (leg coupling 1),

$$H_L(J_\perp)=\sum_{j=1}^{L}\Bigl(J_\perp\,\mathbf S_{1,j}\cdot\mathbf S_{2,j}+\sum_{a=1,2}\mathbf S_{a,j}\cdot\mathbf S_{a,j+1}\Bigr),\qquad \mathbf S_{a,L+1}=\mathbf S_{a,1},$$

we prove:

> **Theorem 1.1 (isotropic ladder).** For J⊥ = 1 and every even L ≥ 32, the ground state of H_L is unique and
> $$\gamma_L>\frac{\log 17.15473}{99/5}>0.1435 .$$
>
> **Theorem 1.2 (all J⊥ ≥ 1).** For every J⊥ ≥ 1 and every even L ≥ 32, the ground state is unique and
> γ_L > max(0.1134, 0.054 J⊥). Equivalently, H_rung + ε H_leg has a gap above 0.054 for every ε ∈ [0, 1].
>
> **Corollary 1.3.** The isotropic ladder is in the same gapped phase as decoupled rung singlets (trivial phase), in
> the sense of automorphic equivalence: the limit of its ring ground states is the image of the rung-singlet product
> state under a symmetric quasi-local automorphism.

The numerical value of the gap at J⊥ = 1 is 0.502(5) (Greven, Birgeneau and Wiese, PRL 77, 1865, 1996). Before this
work, uniform gap certificates for this ladder existed only at five isolated couplings J⊥ ≥ 2.488.

The paper is [`paper/ladder_gap.pdf`](paper/ladder_gap.pdf). The first version (J⊥ = 1 only, Zenodo version 0.1.0,
[doi:10.5281/zenodo.24870933](https://doi.org/10.5281/zenodo.24870933)) is in
[`paper/v1/`](paper/v1/).

## How the proof works

The proof is computer-assisted and has three layers:

1. **Analysis (paper).** It has three parts:
   * **The bootstrap.** A spatial transfer operator for the ladder splits into three symmetry sectors. A purity
     bootstrap with a rational doubling chain turns twisted partition functions on 4, 6 and 8 rungs, plus one trial
     state, into the gap. It adapts the spin-one argument of OpenAI's preprint *The periodic spin-one Haldane gap*
     (2026) and the doubling chain of S. Lu's [CertifiedGaps](https://github.com/LionSR/CertifiedGaps).
   * **The ray.** Log-convexity of partition functions in the coupling extends the result from single couplings to
     closed intervals of couplings.
   * **The phase.** The phase corollary uses the spectral-flow theory of Nachtergaele, Sims and Young.
2. **Finite inputs.** Twisted partition functions and trial energies, computed with rigorous error control by two
   independent implementations.
3. **Lean 4.** The kernel checks the deduction from the finite inputs to the gap.
   * **J⊥ = 1.** The finite inputs are themselves proved in Lean, by compiled evaluation.
   * **The ray.** The finite inputs are Lean hypotheses.

## Repository layout

```
paper/               ladder_gap.tex (+ ray_section.tex), ladder_gap.pdf;  v1/: the J⊥ = 1 paper of Zenodo 0.1.0
isotropic/           Theorem 1.1 (J⊥ = 1)                                       → isotropic/README.md
  python/  data/       first implementation (Python + Arb) and its data
  certifiedgaps/       second implementation (Julia) and Lean proof, as a contribution to CertifiedGaps (PR #134)
  lean/compiled-trial/   the trial inequality inside Lean (compiled run)
  lean/compiled-traces/  the trace table from integer totals; with compiled-trial, the hypothesis-free ladder_gap
ray/                 Theorem 1.2 (J⊥ ≥ 1)                                       → ray/README.md
  certificate/         ray_certificate.json and the independent checker check_ray.py
  pipeline/            the code that produced the certificate, and its inputs (grid traces, trial states)
  second/              second implementation of the inputs (Python + Arb)
  lean/                the Lean library LadderRay (theorem ray_gap)
experiments/below_one/ single couplings below J⊥ = 1 quoted in the Discussion; not part of any theorem
LEAN_STATEMENT.md    the Lean theorems and the definitions their statements use, verbatim, with what is trusted
```

## What is trusted

| Result | Kernel-checked in Lean | Outside the kernel |
|---|---|---|
| Thm 1.1, `gap_of_inputs` (CertifiedGaps) | the deduction from 9 traces + 1 trial energy | the 10 inputs (two implementations agree) |
| Thm 1.1, `ladder_gap` (`isotropic/lean`) | everything; no hypotheses | 10 compiled evaluations (`native_decide`), i.e. the Lean compiler |
| Thm 1.2, `ray_gap` (`ray/lean`) | the deduction from 531 grid enclosures + 49 trial bounds (stated as γ_L > 0.1134, and > 0.054 J⊥ for J⊥ ≥ 3; the 0.054 J⊥ on [1, 3] comes from the per-interval bounds) | the inputs (Julia pipeline; reproduced by the Python second implementation, see below) |
| Cor 1.3 | — | the paper's proof, using published spectral-flow theorems |

**Status of the ray's second implementation:** complete. All 531 grid enclosures lie inside the certificate's
intervals (smallest slack 3.2·10⁻¹² on the log scale) and all 49 trial bounds hold; none is missing. The output is
[`ray/second/compare.txt`](ray/second/compare.txt), ending in `ALL CONTAINED (complete)`.

## Quick checks

```sh
pip install -r requirements.txt
cd ray/certificate && python3 -I check_ray.py ray_certificate.json     # ~20 s
cd ../../isotropic/python && python3 check_table.py                    # J⊥ = 1 enclosures inside the Lean table
```

Building the Lean proofs needs a CertifiedGaps checkout (`52ddcdc`) with the patches of `isotropic/certifiedgaps`; see
`isotropic/README.md` and `ray/lean/README.md`.

## Status and provenance

- The proofs in the paper, the code and the text were produced with an AI assistant (Claude, Anthropic). They have
  been checked by independent AI audits, by two independent implementations of the computations, by an independent
  checker of the ray certificate, and by the Lean kernel as described above.
- **No human specialist has reviewed the paper yet.**
- Credit: the bootstrap and initialization strategy come from OpenAI's preprint on the spin-one Haldane gap. The
  doubling chain, the Lean framework and the verified-spectrum pipeline come from S. Lu's CertifiedGaps. Both are
  cited in the paper; every statement taken from them is re-proved there.

## Citation

See [`CITATION.cff`](CITATION.cff). Please cite the archived version on Zenodo, or the paper.

## License

Code and data are released under the MIT License ([`LICENSE`](LICENSE)). The paper (`paper/`) is released under
CC BY 4.0. The files under `isotropic/certifiedgaps/` are contributions to LionSR/CertifiedGaps and are licensed as in
that repository (Apache 2.0). The Lean files under `ray/lean/` carry the Apache 2.0 header of that repository, since
they build inside it.
