# Single-coupling seed check below J⊥ = 1 (the numbers quoted in the paper's Discussion). NOT part of any
# certificate: the shift uses a float iTEBD trial energy and no interval bridge is applied.
#
#   julia --project=$CG/code/julia single_coupling.jl J b e_trial [margin=1.5e-5]
#   e.g.  single_coupling.jl 9/10 11 -1.111997722202705      → best gap ≈ 0.085
#         single_coupling.jl 17/20 11 -1.0911051556152624    → best gap ≈ 0.051
#
#         single_coupling.jl 3/4 11 -1.0517676751919574    → fails
#
# Inputs: certified 4/6/8-rung traces traces_J<J>_b<b>.json, here or in ray/pipeline/out (from ray/pipeline/traces.jl),
# shifted by a = -e_trial - margin per rung; then the seed (LiftedSeed data) and the paper's chain criterion
# (Theorem 5.5) in exact rationals, over the lifts of ray/pipeline/slack_lib.jl.
const PIPE = joinpath(@__DIR__, "..", "..", "ray", "pipeline")
include(joinpath(PIPE, "slack_lib.jl"))
pr(s) = (p = split(s, "/"); length(p) == 1 ? parse(BigInt, p[1]) // 1 : parse(BigInt, p[1]) // parse(BigInt, p[2]))
tag(x) = string(numerator(x), "_", denominator(x))
J0, b = Q(pr(ARGS[1])), Q(pr(ARGS[2])); e = parse(Float64, ARGS[3])
margin = length(ARGS) >= 4 ? parse(Float64, ARGS[4]) : 1.5e-5
f = "traces_J$(tag(J0))_b$(tag(b)).json"
t0 = JSON3.read(read(isfile(joinpath(@__DIR__, f)) ? joinpath(@__DIR__, f) : joinpath(PIPE, "out", f), String))
a = Q(rationalize(BigInt, -e - margin; tol = 1e-12))
Z = Dict((n, gi) => begin lo, hi = parse.(BigFloat, t0[Symbol("$(n)_$g")][:logZ]) .- BigFloat(b * a * n)
    (Q(rationalize(BigInt, Float64(exp(lo)) * (1 - 1e-12); tol = 1e-16)), Q(rationalize(BigInt, Float64(exp(hi)) * (1 + 1e-12); tol = 1e-16))) end
    for n in (4, 6, 8) for (gi, g) in ((1, "1"), (2, "P"), (3, "C")))
T = tabletol(Dict(k => Q(1, 10^9) for k in keys(Z)); Z = Z)
F0 = bestfilters(T); F = F0 === nothing ? nothing : fixcaps(T, F0; q = IL.QM)
println("J⊥ = $J0, b = $b; shifted 8-rung traces (1, P, C) = ", [round(Float64(Z[(8, g)][1]), digits = 4) for g in 1:3])
F === nothing && (println("  no filters"); exit())
best = nothing
for (j, l) in LIFTS
    S, fails = try LS.build(T; filters = F, q = IL.QM, r = IL.RM, j = j, l = l) catch; (nothing, ["error"]) end
    isempty(fails) || (println("  lift $l/$j: fails ", fails); continue)
    c = PaperChain.certify(S.εs, S.εt)
    g = c === nothing ? nothing : Float64(loggap_lower(c.r, Q(l, j) * b))
    println("  lift $l/$j: εs = ", round(Float64(S.εs), sigdigits = 4), ", εt = ", round(Float64(S.εt), sigdigits = 4), ", gap > ", g)
    g !== nothing && (best === nothing || g > best) && (global best = g)
end
println("best gap bound: ", best === nothing ? "none (fails)" : best)
