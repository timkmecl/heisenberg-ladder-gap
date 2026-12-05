# The `LiftedSeed` data of the isotropic ladder (Lean: Models/HeisenbergLadderSeed.lean), checked
# in exact rationals against exactly the conditions of `LiftedSeed.Valid` (Seed/LiftedSeed.lean),
# so that the kernel `decide` in Lean cannot fail on data this module accepts.
module LiftedSeedData

const Q = Rational{BigInt}

# --- rounding to short decimals -------------------------------------------------------------
function rup(x::Q, d::Int)       # smallest multiple of 10^-d ≥ x
    s = big(10)^d
    return Q(cld(numerator(x) * s, denominator(x)), s)
end
rdown(x::Q, d::Int) = -rup(-x, d)

# --- ion scheme (Seed/Scheme.lean) ----------------------------------------------------------
const INV = [Q[1//12, 3//12, 8//12], Q[1//12, 3//12, -4//12], Q[1//4, -1//4, 0]]
const MULT = [1, 2, 3]

"termBound a lo hi: an upper bound on a·M from lo ≤ M ≤ hi (Lean: termBound)."
function termBound(a::Q, lo, hi)
    a == 0 && return Q(0)
    return a > 0 ? (hi === nothing ? nothing : a * hi) : (lo === nothing ? nothing : a * lo)
end
function linBound(w, lo, hi)
    s = Q(0)
    for g in 1:3
        t = termBound(w[g], lo[g], hi[g]); t === nothing && return nothing; s += t
    end
    return s
end
hiS(T, s, n) = haskey(T, (n, 1)) ? linBound(INV[s], [T[(n, g)][1] for g in 1:3], [T[(n, g)][2] for g in 1:3]) : nothing
function loS(T, s, n)
    haskey(T, (n, 1)) || return nothing
    b = linBound(-INV[s], [T[(n, g)][1] for g in 1:3], [T[(n, g)][2] for g in 1:3])
    return b === nothing ? nothing : -b
end

# --- polynomials as coefficient lists (Transfer/PolynomialFilter.lean) ----------------------
polymul(p, q) = (r = zeros(Q, length(p) + length(q) - 1);
    for i in eachindex(p), j in eachindex(q); r[i+j-1] += p[i] * q[j]; end; r)
filterPoly(a, q) = vcat(zeros(Q, 2a), polymul(q, q))
evalp(p, x) = sum(p[k] * x^(k - 1) for k in eachindex(p))
"Taylor coefficients of p at v."
function shiftp(p, v)
    n = length(p); r = zeros(Q, n)
    for k in 0:n-1, j in k:n-1
        r[k+1] += p[j+1] * binomial(big(j), big(k)) * v^(j - k)
    end
    r
end
reflectp(p) = [isodd(k - 1) ? -p[k] : p[k] for k in eachindex(p)]
raycheck(p, v, B) = (sp = shiftp(p, v); B < sp[1] && all(c -> c >= 0, sp[2:end]))
capcheck(p, v, B) = raycheck(p, v, B) && raycheck(reflectp(p), v, B)
function pairingBound(p, lo, hi)      # lo/hi : k -> moment bound at length k (k = 0, 1, …)
    s = Q(0)
    for k in eachindex(p)
        t = termBound(p[k], lo(k - 1), hi(k - 1)); t === nothing && return nothing; s += t
    end
    s
end

# --- LiftedSeed (Seed/Dominant.lean, Seed/LiftedSeed.lean) ----------------------------------
sectorBound(mass, cap, q, r) = mass <= cap^q ? mass^r : (cap^q)^r + (mass - cap^q)^r
traceBound(M, C, q, r) = sum(MULT[s] * sectorBound(M[s], C[s], q, r) for s in 1:3)
twistBound(M, C, q, r) = sectorBound(M[1], C[1], q, r) + 2 * sectorBound(M[2], C[2], q, r)
polyQ(D, t, x, y) = x^2 + y^2 / 2 + (D - t - x - y)^2 / 3
restBound(D, τ, τ0, t) = max(max(polyQ(D, t, Q(0), Q(0)), polyQ(D, t, τ - t, Q(0))),
    max(polyQ(D, t, τ - t, τ0 - τ), polyQ(D, t, Q(0), τ0 - t)))
function bootchain(D, τ, τ0, t, steps)
    for t′ in steps
        t′^4 + restBound(D, τ, τ0, t)^2 < 1 || return false
        t = t′
    end
    true
end
nthroot_up(x::Q, n::Int, d) = (y = rup(Q(BigFloat(x)^(1 / big(n))), d); while y^n < x; y += Q(1, big(10)^d); end;
    while (y - Q(1, big(10)^d))^n >= x; y -= Q(1, big(10)^d); end; y)

"""
Build the data from a table T[(n, g)] = (lo, hi) (exact) and check every condition.
filters[s] = (a, qcoeffs, cap). Returns a NamedTuple and a Vector of failures.
"""
function build(T; filters, q, r, j, l, d = 8)
    fails = String[]
    chk(c, m) = (c || push!(fails, m))
    lengths = sort(unique(n for (n, _) in keys(T)))
    for s in 1:3
        a, qc, v = filters[s]
        p = filterPoly(a, qc)
        B = pairingBound(p, k -> loS(T, s, k), k -> hiS(T, s, k))
        chk(B !== nothing && capcheck(p, v, B), "filter $s")
    end
    caps = [filters[s][3] for s in 1:3]
    masses = [rup(hiS(T, s, q), 12) for s in 1:3]
    chk(iseven(q) && r >= 1 && 1 <= j <= l, "shape")
    chk(all(masses[s] >= 0 && masses[s] <= 2 * caps[s]^q for s in 1:3), "one bar")
    m, p = traceBound(masses, caps, q, r), twistBound(masses, caps, q, r)
    D = nthroot_up(m^l, j, d); D^j > m^l || (D += Q(1, big(10)^d))
    E = nthroot_up(p^l, j, d); E^j > p^l || (E += Q(1, big(10)^d))
    chk(m^l < D^j && p^l < E^j, "lift")
    τ, τ0 = rup((D + 11E) / 12, d), rup((D + 3E) / 4, d)
    # t₀ ≤ D^{-1/3} with D t₀³ < 1 and D ≤ 2 t₀
    t0 = rdown(Q(BigFloat(D)^(-1 / big(3))), d)
    while !(D * t0^3 < 1); t0 -= Q(1, big(10)^d); end
    chk(D <= 2t0, "D ≤ 2t₀")
    steps = Q[]; t = t0
    for _ in 1:10
        R = restBound(D, τ, τ0, t)
        nxt = min(rdown(Q(BigFloat(1 - R^2)^(1 / big(4))), d), τ)
        while !(nxt^4 + R^2 < 1); nxt -= Q(1, big(10)^d); end
        nxt <= t && break
        push!(steps, nxt); t = nxt
    end
    chk(bootchain(D, τ, τ0, t0, steps), "bootchain")
    last = isempty(steps) ? t0 : steps[end]
    R = restBound(D, τ, τ0, last)
    εs = rup(1 - 1 / (1 + R / last^2)^2, d)
    chk((1 - εs) * (1 + R / last^2)^2 <= 1, "spatial defect")
    qs = traceBound(masses, caps, q, 4r)
    Rq = nthroot_up((qs - 1)^l, j, d); (qs - 1)^l < Rq^j || (Rq += Q(1, big(10)^d))
    chk((qs - 1)^l < Rq^j, "Rq")
    εt = rup(1 - 1 / (1 + Rq)^2, d)
    chk((1 - εt) * (1 + Rq)^2 <= 1, "thermal defect")
    return (; lengths, caps, masses, q, r, j, l, D, E, τ, τ0, t0, steps, Rq, εs, εt), fails
end

end
