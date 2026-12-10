# Certified convexity bridge for the ray: for each coupling interval I = [J_i, J_{i+1}] of a grid,
# an exact rational trace table valid for every J ∈ I, the LiftedSeed check in exact rationals, and
# Lu's certified interval chain. Everything below the inputs is exact (rationals) or Arb.
#
# Inputs (all certified):
#   - g_n(R; J) = log Tr e^{-b H_n(R; J)} at the grid points (out/traces_*.json, from traces.jl:
#     IntervalArithmetic enclosures from Lu's verified_eigen; Float64 endpoints are exact rationals);
#   - per interval, the Arb split trial energy (e_leg, e_rung) of one MPS on L = 64 rungs
#     (trial_cert.jl), so E_trial(J)/64 = e_leg + J e_rung on I.
#
# Gap: the paper's own chain theorem (PaperChain in slack_lib.jl, J = 14, 8 digits), not Lu's
# interval chain.
#
# Bridge (convexity of J ↦ g(J), see the paper): for J ∈ I,
#   upper: g(J) ≤ chord through (J_i, g_i), (J_{i+1}, g_{i+1});
#   lower: g(J) ≥ max(ℓ_L(J), ℓ_R(J)), ℓ_L the secant through J_{i-1}, J_i extended to the right,
#          ℓ_R the secant through J_{i+1}, J_{i+2} extended to the left.
# Shift: a(J) = α₀ + α₁ J (rational, affine) with E_trial(J)/64 < -a(J) checked at both ends of I.
# Shifted log-trace ĝ = g - b n a(J): its upper bound is affine in J (max at an endpoint), its lower
# bound is convex piecewise affine (min at an endpoint or at the crossing of ℓ_L and ℓ_R).
#
#   julia --project=$CG/code/julia bridge.jl grid.json      (grid.json: see make_grid in the handoff)
include(joinpath(@__DIR__, "slack_lib.jl"))
using Nemo; using Nemo: ArbField, QQ
const RR = ArbField(256)

pr(s) = (p = split(String(s), "/"); length(p) == 1 ? Q(parse(BigInt, p[1])) : Q(parse(BigInt, p[1]), parse(BigInt, p[2])))
tag(x) = string(numerator(x), "_", denominator(x))
const TW = (("1", 1), ("P", 2), ("C", 3))

etag(x) = (x < 0 ? "m" : "") * string(abs(numerator(x)), "_", denominator(x))
const EPSMODE = Ref(false)

"""Exact rational enclosure [lo, hi] of g_n(R; x) at a grid point: x = J (log Tr e^{-b H(J)}) or, in ε mode,
x = ε (log Tr e^{-b (H_rung + ε H_leg)}, from traces_eps.jl)."""
function genc(J, b)
    f = EPSMODE[] ? "traces_E$(etag(J))_b$(tag(b)).json" : "traces_J$(tag(J))_b$(tag(b)).json"
    t = JSON3.read(read(joinpath(@__DIR__, "out", f), String))
    Dict((n, gi) => Tuple(Q(parse(Float64, x)) for x in t[Symbol("$(n)_$g")][:logZ]) for n in (4, 6, 8) for (g, gi) in TW)
end


"A rational (15 decimals) strictly above (up) or below (!up) every point of the Arb ball x."
function qbound(x, up::Bool)
    R = Nemo.parent(x); s = big(10)^15
    v = Rational{BigInt}(round(BigInt, Float64(x) * 1e15), s)
    above(q) = R(QQ(numerator(q), denominator(q))) > x
    below(q) = R(QQ(numerator(q), denominator(q))) < x
    if up
        while !above(v); v += 1 // s; end
    else
        while !below(v); v -= 1 // s; end
    end
    return v
end

"Rational lower/upper bounds of exp(x) for rational x (Arb, 256 bits), rounded outward to 15 decimals."
function expQ(x::Q, up::Bool)
    y = exp(RR(QQ(numerator(x), denominator(x))))
    return qbound(y, up)
end

"Box [Lo, Up] for ĝ on [Ji, Jj], from enclosures gm (J_{i-1}), gi, gj, gp (J_{j+1})."
function logbox(Jm, Ji, Jj, Jp, gm, gi, gj, gp, b, n, α0, α1)
    sh(J) = b * n * (α0 + α1 * J)
    Up = max(gi[2] - sh(Ji), gj[2] - sh(Jj))
    # ℓ_L(J) = gi + (gi - gm)(J - Ji)/(Ji - Jm) ≥ lo(gi) + (lo(gi) - hi(gm)) s, s = (J-Ji)/(Ji-Jm) ≥ 0
    ℓL(J) = gi[1] + (gi[1] - gm[2]) * (J - Ji) / (Ji - Jm)
    ℓR(J) = gj[1] + (gj[1] - gp[2]) * (Jj - J) / (Jp - Jj)
    f(J) = max(ℓL(J), ℓR(J)) - sh(J)
    cand = [Ji, Jj]
    sL, sR = (gi[1] - gm[2]) / (Ji - Jm), -(gj[1] - gp[2]) / (Jp - Jj)      # slopes of ℓ_L, ℓ_R
    if sL != sR
        Jx = (gj[1] + (gj[1] - gp[2]) * Jj / (Jp - Jj) - gi[1] + sL * Ji) / (sL - sR)
        Ji < Jx < Jj && push!(cand, Jx)
    end
    Lo = minimum(f, cand)
    Lo <= Up || error("empty box")
    return Lo, Up
end

"Decimal literal m e-k of a rational with denominator a power of 10 (chain entries)."
function declit(q)
    k = 0; m = q
    while denominator(m) != 1
        k2 = max(1, ndigits(denominator(m)) - 1); m *= big(10)^k2; k += k2
    end
    m = numerator(m)
    while k > 0 && m % 10 == 0; m = div(m, 10); k -= 1; end
    return k == 0 ? string(m) : string(m, "e-", k)
end

"All data of the LiftedSeed / Proposition seed instance, as exact rational strings."
function seedrec(S, F)
    qs(x) = string(x)
    Dict("filters" => [Dict("a" => F[k][1], "q" => qs.(F[k][2]), "v" => qs(F[k][3])) for k in 1:3],
         "masses" => qs.(S.masses), "q" => S.q, "r" => S.r, "j" => S.j, "l" => S.l,
         "D" => qs(S.D), "E" => qs(S.E), "tau" => qs(S.τ), "tau0" => qs(S.τ0), "theta1" => qs(S.t0),
         "steps" => qs.(S.steps), "Rq" => qs(S.Rq), "eps_s" => qs(S.εs), "eps_t" => qs(S.εt))
end

function run(gridfile)
    G = JSON3.read(read(gridfile, String))
    EPSMODE[] = get(G, :mode, "J") == "eps"
    b = pr(G[:b]); Js = [pr(x) for x in G[:J]]          # J_0 < … < J_K; intervals [J_i, J_{i+1}], 1 ≤ i ≤ K-2
    enc = Dict(J => genc(J, b) for J in Js)
    margin = pr(get(G, :margin, "3/200000"))
    results = Any[]
    for iv in G[:intervals]
        i = findfirst(==(pr(iv[:Ji])), Js); j = i + 1
        (i >= 2 && j <= length(Js) - 1) || error("interval needs neighbours on both sides")
        Jm, Ji, Jj, Jp = Js[i-1], Js[i], Js[j], Js[j+1]
        tr = JSON3.read(read(joinpath(@__DIR__, String(iv[:trial])), String))
        el_hi, er_hi = pr(replace(String(tr[:e_leg_hi]), "//" => "/")), pr(replace(String(tr[:e_rung_hi]), "//" => "/"))
        # ε mode: E_trial(ε)/64 = e_rung + ε e_leg, so the constant and the slope swap roles (needs ε ≥ 0 on I).
        EPSMODE[] && ((el_hi, er_hi) = (er_hi, el_hi); Ji >= 0 || error("ε interval must lie in [0, ∞)"))
        el_mid = Q(rationalize(BigInt, Float64(el_hi); tol = 1e-12))
        er_mid = Q(rationalize(BigInt, Float64(er_hi); tol = 1e-12))
        α1 = -er_mid; α0 = -el_mid - margin
        # trial: E(J)/64 ≤ el_hi + J er_hi (J > 0) < -a(J) = -(α0 + α1 J), at both ends (affine)
        ok_trial = all(el_hi + J * er_hi < -(α0 + α1 * J) for J in (Ji, Jj))   # J ≥ 0 on I, so J·er ≤ J·er_hi
        ok_trial || error("trial condition fails on [$Ji, $Jj]")
        T = Dict{Tuple{Int,Int},Tuple{Q,Q}}()
        for n in (4, 6, 8), (_, gi_) in TW
            k = (n, gi_)
            Lo, Up = logbox(Jm, Ji, Jj, Jp, enc[Jm][k], enc[Ji][k], enc[Jj][k], enc[Jp][k], b, n, α0, α1)
            T[k] = (expQ(Lo, false), expQ(Up, true))
        end
        r = gapof_paper(T; b0 = b)
        rec = Dict("mode" => EPSMODE[] ? "eps" : "J", "b" => string(b), "Ji" => string(Ji), "Jj" => string(Jj), "a0" => string(α0), "a1" => string(α1),
            "table" => Dict("$(k[1])_$(k[2])" => [string(v[1]), string(v[2])] for (k, v) in T),
            "gap" => r === nothing ? nothing : string(r[5]), "gap_float" => r === nothing ? nothing : r[1], "lift" => r === nothing ? nothing : r[2],
            "eps_s" => r === nothing ? nothing : r[3], "eps_t" => r === nothing ? nothing : r[4],
            "chain" => r === nothing ? nothing : Dict("r" => declit(r[6].r), "eps" => declit(r[6].ε),
                "s" => declit.(r[6].s), "t" => declit.(r[6].t), "J" => length(r[6].s) - 1),
            "seed" => r === nothing ? nothing : seedrec(r[7], r[8]),
            "neighbours" => [string(Jm), string(Jp)],
            "trial" => Dict("file" => String(iv[:trial]), "e_leg_hi" => String(tr[:e_leg_hi]), "e_rung_hi" => String(tr[:e_rung_hi])))
        push!(results, rec)
        println("[$(Float64(Ji)), $(Float64(Jj))]: ", r === nothing ? "FAIL" :
            "gap > $(round(r[1], digits = 5)) (lift $(r[2][2])/$(r[2][1]), εs $(r[3]), εt $(r[4]))"); flush(stdout)
    end
    open(replace(gridfile, ".json" => "_result.json"), "w") do io; JSON3.write(io, results); end
    ok = all(r["gap"] !== nothing for r in results)
    println(ok ? "ALL INTERVALS PASS; uniform gap > $(minimum(r["gap_float"] for r in results))" : "SOME INTERVALS FAIL")
end
run(ARGS[1])
