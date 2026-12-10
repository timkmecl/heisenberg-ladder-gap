# Verify results/certificate_J1.json; throws on any mismatch.
#
#     OPENBLAS_NUM_THREADS=1 julia --project=code/julia \
#         code/models/heisenberg_ladder_isotropic/check.jl          # fast: no spectra
#     ... check.jl --full                                            # recomputes everything
#
# The fast check re-derives the source and tensor hashes, the exact RP and frame identities at
# J⊥ = 1, the seed defects from the stored partition-function enclosures and trial bound (every
# step after the enclosures in exact rationals), and the gap with `certified_gap_bound`.
# `--full` also recomputes the nine verified spectra (checking Tr H = 0 and Tr H² = 9n·4ⁿ/16 on
# each) and the 64-rung trial energy, requires every fresh enclosure strictly inside the stored
# table and the trial bound below -a, and cross-checks in floating point: the table against Lean's
# twisted ladders built entry by entry at n = 4, 6, and the trial formula against the literal MPS
# vector at L = 4, 6.
include(joinpath(@__DIR__, "src", "IsotropicLadder.jl"))
IsotropicLadder.check(; full = "--full" in ARGS)
