# Certified log-traces g_n(R; J) = log Tr e^{-b H_n(R; J)} (no energy shift) of the twisted ladder
# with leg coupling 1 and rung coupling J, for twists R = 1, R_z(π), R_z(2π/3).
# Uses the patched CertifiedGaps model code (TwistedLadder + Lu's verified_eigen); writes nothing there.
#
#   OPENBLAS_NUM_THREADS=1 julia --project=$CG/code/julia traces.jl J [b] [n ...]
#   J, b: rationals like 5/4 (default b = 11, n = 4 6 8). Output: out/traces_J<J>_b<b>.json (merged).
const CG = get(ENV, "CG", "/home/claude/ext/CertifiedGaps")
include(joinpath(CG, "code/models/heisenberg_ladder_isotropic/src/IsotropicLadder.jl"))
using .IsotropicLadder, IntervalArithmetic
const TL = IsotropicLadder.TwistedLadder
using CertifiedGaps.VerifiedSpectra: shifted_log_partition
import JSON3

const Q = Rational{BigInt}
pq(s) = (p = split(s, "/"); length(p) == 1 ? Q(parse(BigInt, p[1])) : Q(parse(BigInt, p[1]), parse(BigInt, p[2])))
const TW = [("1", 0 // 1), ("P", 1 // 1), ("C", 2 // 3)]

"Exact moments for any J: Tr H = 0, Tr H² = (2 + J²)·3n·4ⁿ/16 (3n trace-orthogonal bonds)."
function moments_ok(sp, n, J)
    s1, s2, e1, e2 = Q(0), Q(0), Q(0), Q(0)
    for b in sp
        r = Q(b.radius)
        for c in b.centers
            cq = Q(c)
            s1 += b.multiplicity * cq; s2 += b.multiplicity * cq^2
            e1 += b.multiplicity * r;  e2 += b.multiplicity * (2abs(cq) * r + r^2)
        end
    end
    abs(s1) <= e1 && abs(s2 - (2 + Q(J)^2) * Q(3n * 4^n, 16)) <= e2
end

function main(args)
    J = Rational{Int}(pq(args[1]))
    b = length(args) >= 2 ? pq(args[2]) : Q(11)
    ns = length(args) >= 3 ? parse.(Int, args[3:end]) : [4, 6, 8]
    mkpath(joinpath(@__DIR__, "out"))
    tag(x) = replace(string(numerator(x), "_", denominator(x)))
    file = joinpath(@__DIR__, "out", "traces_J$(tag(J))_b$(tag(b)).json")
    res = isfile(file) ? Dict{String,Any}(String(k) => v for (k, v) in JSON3.read(read(file, String))) : Dict{String,Any}()
    res["J"] = string(J); res["b"] = string(b)
    for n in ns, (g, θ) in TW
        t0 = time()
        sp = TL.twisted_spectrum(n, θ; J = J)
        states = sum(s.multiplicity * length(s.centers) for s in sp)
        states == 4^n || error("H_$n($g): $states states")
        moments_ok(sp, n, J) || error("H_$n($g): moment check fails")
        lz = shifted_log_partition(sp, b, 0)
        e0 = minimum(minimum(s.centers) for s in sp)
        res["$(n)_$g"] = Dict("logZ" => [string(inf(lz)), string(sup(lz))], "E0" => e0,
            "maxrad" => maximum(Float64(s.radius) for s in sp), "secs" => round(time() - t0, digits = 1))
        println("J=$J n=$n $g: logZ ∈ [$(inf(lz)), $(sup(lz))], E0 ≈ $e0, $(round(time() - t0, digits = 1)) s"); flush(stdout)
        open(file, "w") do io; JSON3.write(io, res); end
    end
end
main(ARGS)
