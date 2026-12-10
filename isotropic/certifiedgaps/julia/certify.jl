# Produce results/certificate_J1.json from fresh verified spectra and a fresh trial evaluation
# (about 3 minutes):
#
#     OPENBLAS_NUM_THREADS=1 julia --project=code/julia \
#         code/models/heisenberg_ladder_isotropic/certify.jl
include(joinpath(@__DIR__, "src", "IsotropicLadder.jl"))
IsotropicLadder.produce()
