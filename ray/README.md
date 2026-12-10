# All rung couplings J⊥ ≥ 1 (Theorem 1.2, Section 9 of the paper)

> For every J⊥ ≥ 1 and every even L ≥ 32, the ground state of H_L(J⊥) is unique and γ_L > max(0.1134, 0.054 J⊥).
> Equivalently, H_rung + ε H_leg has a gap above 0.054 for every ε ∈ [0, 1]. (The Lean theorem `ray_gap` states the
> weaker 0.1134 for all J⊥ ≥ 1 and 0.054 J⊥ for J⊥ ≥ 3; on [1, 3] the bound 0.054 J⊥ comes from the per-interval
> bounds, whose minimum of γ/J⊥ is 0.0563.)
> Corollary: the isotropic ladder is in the rung-singlet (trivial) gapped phase.

The J⊥ = 1 seed is run on 49 closed coupling intervals: 33 in the J form `H_leg + J H_rung` on J ∈ [1, 3], and
16 in the ε form `H_rung + ε H_leg` on ε = 1/J⊥ ∈ [0, 1/3]. On each interval the trace table comes from traces at
grid couplings by log-convexity of `x ↦ log Tr e^{-b(A + xB)}` (chord above, extended secants below). The trial
energy is affine in the coupling, with the shift a(x) affine as well.

## Layout

```
certificate/   ray_certificate.json (v2, current), ray_certificate_v1.json, check_ray.py (independent checker),
               mutate_test.py (corruptions that the checker must catch)
pipeline/      the code that produced the certificate, and its inputs
  traces.jl, traces_eps.jl, TwistedLadderJK.jl   verified spectra → log Tr e^{-b H_n(g; x)} at the grid points
  trial.py (+ itebd_orig.py)                      iTEBD trial states (χ = 32; float, not part of the proof)
  trial_cert.jl, run_trials*.sh                   Arb split trial energies ⟨H_leg⟩/64, ⟨H_rung⟩/64
  bridge.jl, slack_lib.jl                         interval tables, seeds and chains per interval
  grid_*.json, grid_*_result.json                 the four grids and their results
  assemble.py                                     → certificate v1;  widen_tables.py: v1 → v2
  interior_check.py                               traces at interior couplings lie in the interval tables
  make_table*.py                                  the certificate tables of the paper
  out/                                            inputs: traces_*.json (grid and interior couplings),
                                                  trialcert_*.json and mps_*_{A,B}.f64 (49 trial states)
second/        second implementation of the inputs (Python + Arb, no shared code); see second/README.md
lean/          Lean 4 formalization (library LadderRay, theorem ray_gap); see lean/README.md
```

## Checking

```sh
pip install -r ../requirements.txt
cd certificate && python3 -I check_ray.py ray_certificate.json     # ~20 s; must end with ALL CHECKS PASS
python3 -I mutate_test.py ray_certificate.json                     # every corruption is caught
```

`check_ray.py` was written from the statements of Section 9, not from the pipeline. Its trusted inputs are the 531
grid enclosures and the 49 trial bounds stored in the certificate:
* `second/` recomputes those inputs independently (about 80 core-hours, mostly 8-rung spectra). The full run is
  done: all 531 enclosures and all 49 trial bounds agree, `second/compare.txt` ends in `ALL CONTAINED (complete)`;
* `lean/` proves in Lean the whole deduction from them to the theorem (standard axioms; about 3 minutes).

Certificate v2 (09 Dec 2026) is v1 with every interval-table entry widened outward by a relative 10⁻¹² and the
sector masses that then fall below the order-8 sector bound raised (`pipeline/widen_tables.py`). The v1 table
margins were about 10⁻¹⁸, which a double-precision re-check would reject. The gap bounds are unchanged.

## Rerunning the pipeline

The Julia scripts run on top of a CertifiedGaps checkout with the isotropic patches applied
(`../isotropic/certifiedgaps/patches`); set `CG=/path/to/CertifiedGaps` and use
`julia --project=$CG/code/julia`. Each script states its usage in its header. The grids are recomputed by
`traces.jl` / `traces_eps.jl` per grid coupling, then `trial.py` + `trial_cert.jl` per interval (`run_trials*.sh`),
then `bridge.jl grid_*.json` and `assemble.py`.
