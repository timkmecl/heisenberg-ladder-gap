# ε form: certified log-traces log Tr e^{-b (H_rung + ε H_leg(R))} (no energy shift), for twists
# R = 1, R_z(π), R_z(2π/3); ε any rational (ε ≤ 0 allowed). Uses TwistedLadderJK.jl (J = 1, K = ε).
# Uses the patched CertifiedGaps model code (TwistedLadder + Lu's verified_eigen); writes nothing there.
#
#   OPENBLAS_NUM_THREADS=1 julia --project=$CG/code/julia traces_eps.jl ε b [n ...]
#   Output: out/traces_E<ε>_b<b>.json (merged); a negative ε is tagged m<p>_<q>.
const CG = get(ENV, "CG", "/home/claude/ext/CertifiedGaps")
include(joinpath(CG, "code/models/heisenberg_ladder_isotropic/src/IsotropicLadder.jl"))
using .IsotropicLadder, IntervalArithmetic
include(joinpath(@__DIR__, "TwistedLadderJK.jl"))
const TL = TwistedLadderJK
using CertifiedGaps.VerifiedSpectra: shifted_log_partition
import JSON3

const Q = Rational{BigInt}
pq(s) = (p = split(s, "/"); length(p) == 1 ? Q(parse(BigInt, p[1])) : Q(parse(BigInt, p[1]), parse(BigInt, p[2])))
const TW = [("1", 0 // 1), ("P", 1 // 1), ("C", 2 // 3)]

"Exact moments: Tr H = 0, Tr H² = (2K² + J²)·3n·4ⁿ/16 (3n trace-orthogonal bonds); here J = 1, K = ε."
function moments_ok(sp, n, J, K)
    s1, s2, e1, e2 = Q(0), Q(0), Q(0), Q(0)
    for b in sp
        r = Q(b.radius)
        for c in b.centers
            cq = Q(c)
            s1 += b.multiplicity * cq; s2 += b.multiplicity * cq^2
            e1 += b.multiplicity * r;  e2 += b.multiplicity * (2abs(cq) * r + r^2)
        end
    end
    abs(s1) <= e1 && abs(s2 - (2 * Q(K)^2 + Q(J)^2) * Q(3n * 4^n, 16)) <= e2
end

function main(args)
    E = Rational{Int}(pq(args[1]))
    b = length(args) >= 2 ? pq(args[2]) : Q(11)
    ns = length(args) >= 3 ? parse.(Int, args[3:end]) : [4, 6, 8]
    mkpath(joinpath(@__DIR__, "out"))
    tag(x) = (x < 0 ? "m" : "") * string(abs(numerator(x)), "_", denominator(x))
    file = joinpath(@__DIR__, "out", "traces_E$(tag(E))_b$(tag(b)).json")
    res = isfile(file) ? Dict{String,Any}(String(k) => v for (k, v) in JSON3.read(read(file, String))) : Dict{String,Any}()
    res["eps"] = string(E); res["b"] = string(b)
    for n in ns, (g, θ) in TW
        t0 = time()
        sp = TL.twisted_spectrum(n, θ; J = 1 // 1, K = E)
        states = sum(s.multiplicity * length(s.centers) for s in sp)
        states == 4^n || error("H_$n($g): $states states")
        moments_ok(sp, n, 1, E) || error("H_$n($g): moment check fails")
        lz = shifted_log_partition(sp, b, 0)
        e0 = minimum(minimum(s.centers) for s in sp)
        res["$(n)_$g"] = Dict("logZ" => [string(inf(lz)), string(sup(lz))], "E0" => e0,
            "maxrad" => maximum(Float64(s.radius) for s in sp), "secs" => round(time() - t0, digits = 1))
        println("ε=$E n=$n $g: logZ ∈ [$(inf(lz)), $(sup(lz))], E0 ≈ $e0, $(round(time() - t0, digits = 1)) s"); flush(stdout)
        open(file, "w") do io; JSON3.write(io, res); end
    end
end
main(ARGS)
