# Experiments: single couplings below J⊥ = 1

**Not part of any theorem, certificate or Lean proof.** This folder backs one sentence of the paper's Discussion:
the J⊥ = 1 seed shape still gives a gap bound at single couplings below 1, namely 0.085 at J⊥ = 0.9 and 0.051 at
0.85, and fails at 0.75.

What is and is not rigorous here:
* the 4-, 6- and 8-rung traces are certified enclosures (`ray/pipeline/traces.jl`); those at 0.9 and 0.85 are in
  `ray/pipeline/out/`, the one at 0.75 is in this folder;
* the shift uses a **float** iTEBD trial energy (`trial_energies.json`, from `ray/pipeline/trial.py J 32`), not a
  certified one;
* there is no interval bridge: each run is one coupling.
The seed conditions and the chain criterion are then checked in exact rationals, as in the ray pipeline.

    export CG=/path/to/CertifiedGaps          # with the isotropic patches, as for ray/pipeline
    julia --project=$CG/code/julia single_coupling.jl 9/10 11 -1.111997722202705     # best gap bound 0.0849
    julia --project=$CG/code/julia single_coupling.jl 17/20 11 -1.0911051556152624   # best gap bound 0.0506
    julia --project=$CG/code/julia single_coupling.jl 3/4 11 -1.0517676751919574     # fails

Each run takes about a minute. The cause of the failure at 0.75 is finite size: the 8-rung ring's ground energy
per rung lies further below the bulk value as J⊥ decreases, so the shifted untwisted trace grows.
