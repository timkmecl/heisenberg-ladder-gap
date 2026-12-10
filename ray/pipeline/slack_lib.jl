const CG = get(ENV, "CG", "/home/claude/ext/CertifiedGaps")
include(joinpath(CG, "code/models/heisenberg_ladder_isotropic/src/IsotropicLadder.jl"))
using .IsotropicLadder; const IL = IsotropicLadder; const LS = IL.LiftedSeedData
using CertifiedGaps.Recurrence: certified_gap_bound
import JSON3
const Q = IL.Q
const CJ = JSON3.read(read(IL.CERT, String))
pq(s) = IL.qparse(String(s))
const Z0 = Dict((parse(Int, split(String(k), "_")[1]), IL.GIDX[split(String(k), "_")[2]]) =>
          (pq(v[1]), pq(v[2])) for (k, v) in pairs(CJ[:inputs][:partition_functions]))

"Table from enclosures Z (default the J⊥ = 1 ones) widened by relative tol[k] (lo and hi separately allowed)."
tabletol(tol; Z = Z0) = Dict(k => (LS.rdown(lo * (1 - (tol[k] isa Tuple ? tol[k][1] : tol[k])), 15),
                                    LS.rup(hi * (1 + (tol[k] isa Tuple ? tol[k][2] : tol[k])), 15)) for (k, (lo, hi)) in Z)

function mincap(T, s, a, t)
    p = LS.filterPoly(a, Q[-t, 0, 1])
    B = LS.pairingBound(p, k -> LS.loS(T, s, k), k -> LS.hiS(T, s, k))
    B === nothing && return nothing
    ok(v) = LS.capcheck(p, v, B)
    hi = Q(3); ok(hi) || return nothing
    lo = Q(0)
    for _ in 1:24
        mid = (lo + hi) / 2
        ok(mid) ? (hi = mid) : (lo = mid)
    end
    return LS.rup(hi, 5)
end
function bestfilters(T)
    F = Dict{Int,Any}()
    for s in 1:3
        best = nothing
        for a in 1:3, ti in 0:60
            t = Q(ti, 200)
            v = mincap(T, s, a, t)
            v === nothing && continue
            (best === nothing || v < best[3]) && (best = (a, Q[-t, 0, 1], v))
        end
        best === nothing && return nothing
        F[s] = best
    end
    F
end
const LIFTS = [(5, 9), (1, 2), (4, 7), (3, 5), (2, 3), (3, 4), (1, 1), (5, 6), (2, 1)]
"Best (gap, lift, εs, εt) over lifts for table T, or nothing."
function gapof(T; q = IL.QM, r = IL.RM, b0 = IL.B0)
    F = bestfilters(T); F === nothing && return nothing
    best = nothing
    for (j, l) in LIFTS
        j <= l || continue
        S, fails = try LS.build(T; filters = F, q = q, r = r, j = j, l = l) catch; (nothing, ["error"]) end
        isempty(fails) || continue
        g = certified_gap_bound(S.εs, S.εt, Q(l, j) * b0)
        g.bound === nothing && continue
        (best === nothing || g.bound > best[5]) && (best = (Float64(g.bound), (j, l), Float64(S.εs), Float64(S.εt), g.bound))
    end
    best
end

# ---------------------------------------------------------------------------------------------
# The paper's own chain criterion (Theorem "Chain criterion", sec:bootstrap), checked in exact
# rationals. Independent re-implementation; same parameters as the J = 1 proof (J = 14, 8 digits).
module PaperChain
const Qb = Rational{BigInt}
z(a, b) = 1 - (1 - b) * (1 - a)^2
f(x) = x^2 / (2 * (1 - x)^2)
"Smallest decimal with `d` significant digits that is ≥ x (x > 0)."
function rup_sig(x::Qb, d::Int)
    e = floor(Int, log10(BigFloat(x; precision = 256)))
    k = d - 1 - e
    s = k >= 0 ? big(10)^k // 1 : 1 // big(10)^(-k)
    return Qb(cld(numerator(x * s), denominator(x * s))) / s
end
function rdown_sig(x::Qb, d::Int)
    e = floor(Int, log10(BigFloat(x; precision = 256)))
    k = d - 1 - e
    s = k >= 0 ? big(10)^k // 1 : 1 // big(10)^(-k)
    return Qb(fld(numerator(x * s), denominator(x * s))) / s
end
"The chain s_j, t_j (j = 0…J) of the theorem, rounded up, or nothing if some z(·,·) ≥ 1."
function chain(εs::Qb, εt::Qb; J = 14, digits = 8)
    s, t = [rup_sig(εs, digits)], [rup_sig(εt, digits)]
    for _ in 1:J
        z(s[end], t[end]) < 1 || return nothing
        push!(s, rup_sig(f(z(s[end], t[end])), digits))
        z(t[end], s[end]) < 1 || return nothing
        push!(t, rup_sig(f(z(t[end], s[end])), digits))
    end
    return s, t
end
"All hypotheses of the theorem, item by item (s, t are 1-indexed: s[j+1] = s_j)."
function valid(εs, εt, s, t, r, ε)
    J = length(s) - 1
    (εs <= s[1] && εt <= t[1]) || return false                                   # item 1
    r >= 1 || return false
    for j in 0:J-1                                                                # items 2, 3
        zj = z(s[j+1], t[j+1]); zj < 1 || return false
        f(zj) <= s[j+2] || return false
        z2 = z(t[j+1], s[j+2]); z2 < 1 || return false
        f(z2) <= t[j+2] || return false
        r^(big(2)^j) * zj < 1 - zj || return false
    end
    return s[end] <= ε && t[end] <= ε && ε <= 1 // 100 && r^(big(2)^J) * 5ε <= 1  # item 4
end
"Largest 8-digit r (found in BigFloat, then checked exactly), or nothing."
function best_r(εs, εt, s, t, ε; digits = 8)
    J = length(s) - 1
    setprecision(BigFloat, 512) do
        logs = [log((1 - BigFloat(z(s[j+1], t[j+1]))) / BigFloat(z(s[j+1], t[j+1]))) / big(2)^j for j in 0:J-1]
        push!(logs, -log(5 * BigFloat(ε)) / big(2)^J)
        r = rdown_sig(Qb(exp(minimum(logs)) * (1 - big(10)^-40)), digits)
        e = floor(Int, log10(BigFloat(r))) - digits + 1
        step = e >= 0 ? big(10)^e // 1 : 1 // big(10)^(-e)
        while r > 1 && !valid(εs, εt, s, t, r, ε); r -= step; end
        return r > 1 ? r : nothing
    end
end
"(r, ε, s, t) certifying the theorem for seed defects (εs, εt), or nothing."
function certify(εs, εt; J = 14, digits = 8)
    c = chain(Qb(εs), Qb(εt); J, digits); c === nothing && return nothing
    s, t = c; ε = max(s[end], t[end]); ε <= 1 // 100 || return nothing
    r = best_r(Qb(εs), Qb(εt), s, t, ε; digits); r === nothing && return nothing
    valid(Qb(εs), Qb(εt), s, t, r, ε) || error("internal: chain not valid")
    return (; r, ε, s, t)
end
end

using Nemo: ArbField as _AF, QQ as _QQ
"Rational lower bound of log(r)/β (Arb, 256 bits), 12 decimals."
function loggap_lower(r, β)
    R = _AF(256); y = log(R(_QQ(numerator(r), denominator(r)))) / R(_QQ(numerator(β), denominator(β)))
    v = Rational{BigInt}(floor(BigInt, Float64(y) * 1e12), big(10)^12)
    while !(R(_QQ(numerator(v), denominator(v))) < y); v -= 1 // big(10)^12; end
    return v
end

"""Best certified gap over lifts using the paper's chain theorem: (gap float, (j, l), εs, εt,
gap exact lower bound, chain (r, ε, s, t)), or nothing."""
function gapof_paper(T; q = IL.QM, r = IL.RM, b0 = IL.B0)
    F0 = bestfilters(T); F0 === nothing && return nothing
    F = fixcaps(T, F0; q = q); F === nothing && return nothing
    best = nothing
    for (j, l) in LIFTS
        j <= l || continue
        S, fails = try LS.build(T; filters = F, q = q, r = r, j = j, l = l) catch; (nothing, ["error"]) end
        isempty(fails) || continue
        c = PaperChain.certify(S.εs, S.εt); c === nothing && continue
        β = Q(l, j) * b0
        g = loggap_lower(c.r, β)
        (best === nothing || g > best[5]) && (best = (Float64(g), (j, l), Float64(S.εs), Float64(S.εt), g, c, S, F))
    end
    best
end

"""Raise each sector's cap, if needed, so that the 'one bar' condition mass ≤ 2 cap^q holds (a larger
cap is always admissible in the filter lemma; the filter check is redone exactly)."""
function fixcaps(T, F; q = IL.QM)
    G = Dict{Int,Any}()
    for s in 1:3
        a, qc, v = F[s]
        mass = LS.rup(LS.hiS(T, s, q), 12)
        if mass > 2 * v^q
            w = LS.rup(Q(BigFloat(mass / 2)^(1 / big(q))), 5)
            while 2 * w^q < mass; w += Q(1, 10^5); end
            p = LS.filterPoly(a, qc)
            B = LS.pairingBound(p, k -> LS.loS(T, s, k), k -> LS.hiS(T, s, k))
            (B !== nothing && LS.capcheck(p, w, B)) || return nothing
            v = w
        end
        G[s] = (a, qc, v)
    end
    G
end
