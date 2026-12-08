"""
    IsotropicLadder

Gap certificate for the periodic two-leg spin-½ Heisenberg ladder at the isotropic point
J_leg = J⊥ = 1, from the moment-and-trial seed at (n₀, β) = (32, 99/5) (Kmecl, "A uniform spectral
gap for the isotropic two-leg spin-½ Heisenberg ladder", 2026; the seed adapts the OpenAI spin-1
initialization, in the form of the Lean `LiftedSeed`):

1. Rigorous spectra of H_n(R) for n ∈ {4, 6, 8} and closing-bond rotations R ∈ {1, R_z(π),
   R_z(2π/3)} at b₀ = 11: R = 1 by the core pipeline (`verified_ring_spectrum` of
   `HeisenbergLadder.ladder_model(1)`); the twists by `TwistedLadder` (uniform-gauge blocks,
   entries in interval arithmetic) and the core `verified_eigen`. Their shifted traces, widened
   by 5·10⁻⁹ and rounded outward to 9 decimals, are the trace table of the Lean hypothesis
   `LadderTable`. The margin leaves room for a later, independent enclosure (for instance an
   integer computation in Lean) to land inside the same table.
2. The trial bound E₀(64) < −64a from a χ = 32 MPS (`TrialEnergy`, Arb ball arithmetic): the Lean
   hypothesis on `physicalSpectrum 1 64`.
3. The `LiftedSeed` data (`LiftedSeedData`: every condition of the Lean `LiftedSeed.Valid` in exact
   rationals), the seed defects, and the gap from the core `certified_gap_bound`.

The Lean theorem `CertifiedGaps.HeisenbergLadder.Magic.gap_of_inputs` derives the gap from exactly
the table and the trial bound certified here; `check` verifies that the data in
`Models/HeisenbergLadderSeed.lean` are the certified ones. The reflection-positivity and frame
identities are those of the J⊥-ladder model (`HeisenbergLadder.ladder_rp`, `check_frame`).
"""
module IsotropicLadder

using CertifiedGaps, LinearAlgebra, SparseArrays, IntervalArithmetic, Dates
import Nemo
using CertifiedGaps.VerifiedSpectra, CertifiedGaps.RingModels
using CertifiedGaps.Recurrence: certified_gap_bound
using CertifiedGaps.Results: write_result, read_result, sha256_file
using CertifiedGaps.ExactArithmetic: parse_rational

const BASE = normpath(joinpath(@__DIR__, ".."))
const ROOT = normpath(joinpath(BASE, "..", "..", ".."))
const LADDER = normpath(joinpath(BASE, "..", "heisenberg_ladder", "src", "HeisenbergLadder.jl"))
include(LADDER)
include("TwistedLadder.jl")
include("TrialEnergy.jl")
include("LiftedSeedData.jl")
using .HeisenbergLadder, .TwistedLadder, .TrialEnergy, .LiftedSeedData

__init__() = BLAS.set_num_threads(1)

const Q = Rational{BigInt}
const FORMAT = "CertifiedGaps isotropic ladder lifted seed v2"
const CERT = joinpath(BASE, "results", "certificate_J1.json")
const MPS = (joinpath(BASE, "results", "mps_A.f64"), joinpath(BASE, "results", "mps_B.f64"))
const LEAN_SEED = joinpath(ROOT, "code", "lean", "CertifiedGaps", "Models", "HeisenbergLadderSeed.lean")

# The seed (Lean: `ladderSeed`).
const A_SHIFT = Q(115607, 100000)               # κ, the energy shift per rung
const B0 = Q(11)                                # β₀ of the table
const QM, RM, JL, LL = 8, 2, 5, 9               # masses at order 8, k = q r = 16, lift β = (9/5) β₀
const K = QM * RM                               # n₀ = 2k = 32, trial ring 4k = 64
const BETA = Q(LL, JL) * B0                     # 99/5
const FILTERS = Dict(1 => (2, Q[-7//100, 0, 1], Q(100121, 100000)),   # x⁴ (x² - t)², cap v
    2 => (2, Q[-1//20, 0, 1], Q(10399, 20000)), 3 => (2, Q[-11//100, 0, 1], Q(38697, 50000)))
const TABLE_DIGITS = 9
const TABLE_MARGIN = Q(5, 10^9)                 # widening before rounding
const TWISTS = Dict("P" => Q(1), "C" => Q(2, 3))   # θ/π: R_z(π), R_z(2π/3)
const GIDX = Dict("1" => 1, "P" => 2, "C" => 3)

str(q::Q) = string(numerator(q), "//", denominator(q))
qparse(s) = parse_rational(string(s))

"Enclosures of Z_n(b₀, R) = Tr e^{−b₀(H_n(R) + a n)} from fresh verified spectra."
function partition_functions(; progress = false)
    Z = Dict{Tuple{Int,String},Interval{Float64}}()
    info = Dict{String,Any}()
    model = HeisenbergLadder.ladder_model(1)
    for n in (4, 6, 8)
        specs = Dict("1" => verified_ring_spectrum(model, n))
        for (g, θ) in TWISTS
            specs[g] = TwistedLadder.twisted_spectrum(n, θ)
        end
        for (g, sp) in specs
            states = sum(s.multiplicity * length(s.centers) for s in sp)
            states == 4^n || error("spectrum of H_$n($g) has $states states, expected $(4^n)")
            check_moments(sp, n) || error("spectrum of H_$n($g) violates Tr H = 0 or Tr H² = 9n 4ⁿ/16")
            Z[(n, g)] = exp(shifted_log_partition(sp, B0, -A_SHIFT * n))
            info["$(n)_$g"] = Dict("max_radius" => maximum(Float64(s.radius) for s in sp),
                "largest_block" => maximum(length(s.centers) for s in sp), "blocks" => length(sp))
            progress && println("Z_$n(b₀, $g) ∈ ", Z[(n, g)])
        end
    end
    return Z, info
end

"""
Exact moment identities of every twisted ring, independent of the twist R (each bond is
`∑ R_{αβ} S^α ⊗ S^β` with R orthogonal, distinct bonds are trace-orthogonal, and there are 3n bonds):
`Tr H_n(R) = 0` and `Tr H_n(R)² = 9n·4ⁿ/16`. Checked in exact rationals on the enclosures
(centers are dyadic, so `|λ - c| ≤ r` gives `|Σλ - Σc| ≤ Nr` and `|λ² - c²| ≤ 2|c|r + r²`).
Catches a missing, duplicated or mis-weighted block; it does not see the twist angle.
"""
function check_moments(sp, n)
    s1, s2, e1, e2 = Q(0), Q(0), Q(0), Q(0)
    for b in sp
        r = Q(b.radius)
        for c in b.centers
            cq = Q(c)
            s1 += b.multiplicity * cq
            s2 += b.multiplicity * cq^2
            e1 += b.multiplicity * r
            e2 += b.multiplicity * (2abs(cq) * r + r^2)
        end
    end
    return abs(s1) <= e1 && abs(s2 - Q(9n * 4^n, 16)) <= e2
end

"""
The trace table: the enclosures widened by `TABLE_MARGIN` and rounded outward to `TABLE_DIGITS`
decimals (exact).
"""
table_from(Z) = Dict((n, GIDX[g]) => (LiftedSeedData.rdown(Q(inf(z)) - TABLE_MARGIN, TABLE_DIGITS),
    LiftedSeedData.rup(Q(sup(z)) + TABLE_MARGIN, TABLE_DIGITS)) for ((n, g), z) in Z)

"Trial energy per rung at L = 4k (Arb ball), the two norm balls, and an exact upper bound."
function trial_bound()
    e, nin, nout = TrialEnergy.energy_per_rung(MPS..., 4K)
    (Nemo.is_positive(nin) && Nemo.is_positive(nout)) || error("trial norm balls are not positive")
    up = Q(round(BigInt, Float64(e) * 1e15) - 1, 10^15)
    while !(Nemo.parent(e)(Nemo.QQ(numerator(up), denominator(up))) > e)
        up += Q(1, 10^15)
    end
    return (; ball = string(e), upper = up, norm_in = string(nin), norm_out = string(nout))
end

"The seed data from a table; throws unless every `LiftedSeed.Valid` condition holds."
function seed_from(T)
    S, fails = LiftedSeedData.build(T; filters = FILTERS, q = QM, r = RM, j = JL, l = LL)
    isempty(fails) || error("LiftedSeed conditions fail: $fails")
    return S
end

"The Lean literal `me-k` of a terminating decimal."
function lit(x::Q)
    k, y = 0, x
    while denominator(y) != 1
        y *= 10; k += 1; k > 60 && error("not a decimal: $x")
    end
    return k == 0 ? string(numerator(y)) : string(numerator(y), "e-", k)
end

"The data lines of `Models/HeisenbergLadderSeed.lean` for a table and seed (whitespace-free)."
function lean_lines(T, S)
    rows(sel) = "[" * join(["[" * join([lit(T[(n, g)][sel]) for g in 1:3], ",") * "]"
                            for n in (4, 6, 8)], ",") * "]"
    return ["deftableLoRows:List(Listℚ):=" * rows(1), "deftableHiRows:List(Listℚ):=" * rows(2),
        "mass:=![" * join(lit.(S.masses), ",") * "]", "D:=" * lit(S.D), "E:=" * lit(S.E),
        "tau:=" * lit(S.τ), "tau0:=" * lit(S.τ0), "t₀:=" * lit(S.t0),
        "steps:=[" * join(lit.(S.steps), ",") * "]", "Rq:=" * lit(S.Rq),
        "spatialDefect:=" * lit(S.εs), "thermalDefect:=" * lit(S.εt)]
end

"Every data line is in the Lean file (whitespace ignored)."
function check_lean(T, S)
    src = replace(read(LEAN_SEED, String), r"\s+" => "")
    for l in lean_lines(T, S)
        occursin(l, src) || error("Lean seed file does not contain `$l`")
    end
    return true
end

"RP identity and frame identities of the J⊥ = 1 ladder (exact)."
function check_model()
    model = HeisenbergLadder.ladder_model(1)
    verify_rp(model, HeisenbergLadder.ladder_rp(model)) || error("RP identity fails")
    HeisenbergLadder.check_frame(1)
    return true
end

sources() = Dict(f => sha256_file(joinpath(BASE, f)) for f in
    ("src/IsotropicLadder.jl", "src/TwistedLadder.jl", "src/TrialEnergy.jl",
     "src/LiftedSeedData.jl", "check.jl", "certify.jl"))

# Lean's spin matrices `spinHalf` and `legS` (leg 1 is the left tensor factor), as Float64.
const SPIN = [ComplexF64[0 0.5; 0.5 0], ComplexF64[0 -0.5im; 0.5im 0], ComplexF64[0.5 0; 0 -0.5]]
const E2 = Matrix{ComplexF64}(I, 2, 2)
lean_legS(a, α) = a == 1 ? kron(SPIN[α], E2) : kron(E2, SPIN[α])

"`A` on rung `j` of an `n`-rung ring (rung 1 is the leftmost tensor factor), sparse."
on_rung(A, j, n) = reduce(kron, [sparse(i == j ? A : Matrix{ComplexF64}(I, 4, 4)) for i in 1:n])

"""
Lean's `physicalTwisted 1 R n` written out from its definition, with no change of gauge and no
symmetry blocks: leg bonds `∑_a ∑_α S^α_{a,j} S^α_{a,j+1}`, the closing bond `n → 1` with
`∑_a ∑_{αβ} R_{αβ} S^α_{a,n} S^β_{a,1}`, and the rung terms `S_{1,j} · S_{2,j}`.
"""
function lean_twisted(n, R)
    H = spzeros(ComplexF64, 4^n, 4^n)
    for j in 1:n, a in 1:2, α in 1:3, β in 1:3
        k = j % n + 1
        w = j < n ? (α == β ? 1.0 : 0.0) : R[α, β]
        iszero(w) || (H += w * on_rung(lean_legS(a, α), j, n) * on_rung(lean_legS(a, β), k, n))
    end
    rung = sum(kron(SPIN[α], SPIN[α]) for α in 1:3)
    for j in 1:n
        H += on_rung(rung, j, n)
    end
    return H
end

const C3 = sqrt(3) / 2
const LEAN_ROTS = Dict(1 => Matrix(1.0I, 3, 3), 2 => [-1.0 0 0; 0 -1 0; 0 0 1],
    3 => [-0.5 -C3 0; C3 -0.5 0; 0 0 1])           # 1, pRot, cRot

"""
Dense floating-point cross-check (not part of the proof): the shifted traces
`e^{-b₀an} Tr e^{-b₀ H}` of Lean's twisted ladders built entry by entry (`lean_twisted`), at
`n = 4` (256×256) and `n = 6` (4096×4096). They must lie inside the table, which ties the
uniform-gauge block computation of `TwistedLadder` to the Lean definition.
"""
function seam_traces(n)
    out = Dict{Int,Float64}()
    for (g, R) in LEAN_ROTS
        ev = eigvals(Hermitian(Matrix(lean_twisted(n, R))))
        out[g] = sum(exp.(-Float64(B0) .* (ev .+ Float64(A_SHIFT) * n)))
    end
    return out
end

"""
Floating-point cross-check (not part of the proof) of the trial-energy formula of `TrialEnergy`:
at `L = 4, 6` build the vector `ψ_L` literally from the MPS tensors and compute its Rayleigh
quotient with Lean's ladder (`lean_twisted(L, 1)`). Returns the largest deviation per rung.
"""
function trial_crosscheck()
    A, B = TrialEnergy.read_tensor(MPS[1]), TrialEnergy.read_tensor(MPS[2])
    dev = 0.0
    for L in (4, 6)
        v = zeros(4^L)
        for idx in 0:4^L-1
            d = reverse(digits(idx; base = 4, pad = L))
            M = Matrix(1.0I, size(A, 1), size(A, 1))
            for (j, σ) in enumerate(d)
                M = M * (isodd(j) ? A[:, σ+1, :] : B[:, σ+1, :])
            end
            v[idx+1] = tr(M)
        end
        rq = real(dot(v, lean_twisted(L, LEAN_ROTS[1]) * v)) / dot(v, v) / L
        e, _, _ = TrialEnergy.energy_per_rung(MPS..., L)
        dev = max(dev, abs(rq - Float64(e)))
    end
    return dev
end

"Produce results/certificate_J1.json from fresh verified spectra and a fresh trial evaluation."
function produce(; progress = true)
    check_model()
    t = @elapsed (Z, info) = partition_functions(; progress)
    T = table_from(Z)
    tt = @elapsed tr = trial_bound()
    tr.upper < -A_SHIFT || error("trial bound $(Float64(tr.upper)) is not below -a")
    S = seed_from(T)
    g = certified_gap_bound(S.εs, S.εt, BETA)
    g.bound === nothing && error("certified_gap_bound failed")
    data = Dict{String,Any}(
        "format" => FORMAT,
        "claim" => "every even ring length L >= n0 = 32 rungs has a unique ground state and spectral gap > gap_lower_bound",
        "J" => "1",
        "params" => Dict("J" => "1"),
        "seed" => Dict("n0" => 2K, "beta0" => str(BETA), "eps_s" => str(S.εs), "eps_t" => str(S.εt),
            "gap_lower_bound" => str(Q(g.bound))),
        "gap_lower_bound" => str(Q(g.bound)),
        "gap_lower_bound_decimal" => g.bound,
        "lean" => Dict("theorem" => "CertifiedGaps.HeisenbergLadder.Magic.gap_of_inputs",
            "seed_file" => "code/lean/CertifiedGaps/Models/HeisenbergLadderSeed.lean",
            "data_lines" => lean_lines(T, S)),
        "inputs" => Dict(
            "shift_a" => str(A_SHIFT), "b0" => str(B0), "q" => QM, "r" => RM, "lift" => "$LL/$JL",
            "filters" => Dict(string(s) => [f[1], str.(f[2]), str(f[3])] for (s, f) in FILTERS),
            "partition_functions" => Dict("$(n)_$g" => [str(Q(inf(z))), str(Q(sup(z)))] for ((n, g), z) in Z),
            "table" => Dict("$(n)_$g" => str.(collect(T[(n, gi)])) for n in (4, 6, 8) for (g, gi) in GIDX),
            "spectra" => info,
            "trial" => Dict("L" => 4K, "energy_per_rung_ball" => tr.ball,
                "energy_per_rung_upper" => str(tr.upper), "norm_in" => tr.norm_in, "norm_out" => tr.norm_out,
                "mps_sha256" => [sha256_file(p) for p in MPS])),
        "derived" => Dict("masses" => str.(S.masses), "D" => str(S.D), "E" => str(S.E), "tau" => str(S.τ),
            "tau0" => str(S.τ0), "t0" => str(S.t0), "steps" => str.(S.steps), "Rq" => str(S.Rq)),
        "metadata" => Dict("source_sha256" => sources(), "julia" => string(VERSION),
            "blas_threads" => BLAS.get_num_threads(), "seconds_spectra" => t, "seconds_trial" => tt,
            "created_utc" => string(now(UTC)), "certified" => true))
    write_result(CERT, data)
    progress && println("wrote $CERT: gap > $(g.bound) for even L ≥ $(2K)")
    progress && println("Lean data lines:\n  ", join(lean_lines(T, S), "\n  "))
    return data
end

"""
    check(; full = false)

Fast (seconds): hashes, RP and frame identities, the seed from the stored table (exact; every
`LiftedSeed.Valid` condition), the gap from `certified_gap_bound`, and that the Lean seed file
carries exactly these data. `full`: also recomputes the nine spectra and the trial energy
(about 6 minutes), requires every fresh enclosure strictly inside its table interval with the exact
moment identities, and the fresh trial bound below `-a`; then, in floating point, cross-checks the
table against Lean's twisted ladders built entry by entry at n = 4, 6, and the trial formula against
the literal MPS vector at L = 4, 6.
"""
function check(; full = false)
    d = read_result(CERT, Dict{String,Any})
    d["format"] == FORMAT || error("unknown format")
    for (f, h) in d["metadata"]["source_sha256"]
        f in ("check.jl", "certify.jl") && continue
        sha256_file(joinpath(BASE, f)) == h || error("source $f changed since the certificate was made")
    end
    [sha256_file(p) for p in MPS] == d["inputs"]["trial"]["mps_sha256"] || error("MPS tensors changed")
    check_model()
    T = Dict{Tuple{Int,Int},Tuple{Q,Q}}()
    for (key, (lo, hi)) in d["inputs"]["table"]
        n, g = split(key, "_")
        T[(parse(Int, n), GIDX[g])] = (qparse(lo), qparse(hi))
    end
    eup = qparse(d["inputs"]["trial"]["energy_per_rung_upper"])
    eup < -A_SHIFT || error("stored trial bound is not below -a")
    S = seed_from(T)
    (S.εs == qparse(d["seed"]["eps_s"]) && S.εt == qparse(d["seed"]["eps_t"])) ||
        error("seed defects differ from the certificate")
    g = certified_gap_bound(S.εs, S.εt, BETA)
    Q(g.bound) == qparse(d["gap_lower_bound"]) || error("gap bound differs from the certificate")
    lean_lines(T, S) == d["lean"]["data_lines"] || error("stored Lean data lines differ")
    check_lean(T, S)
    println("PASS (fast): hashes, RP and frame identities at J⊥ = 1, LiftedSeed.Valid for the table, ",
        "seed (32, 99/5) with εₛ = ", Float64(S.εs), ", εₜ = ", Float64(S.εt), ", gap > ", g.bound,
        " for even L ≥ 32; the Lean seed file carries these data")
    if full
        Zf, _ = partition_functions()
        for ((n, gname), z) in Zf
            lo, hi = T[(n, GIDX[gname])]
            (lo < Q(inf(z)) && Q(sup(z)) < hi) ||
                error("fresh Z_$n($gname) = [$(inf(z)), $(sup(z))] is not strictly inside the table")
        end
        tr = trial_bound()
        tr.upper < -A_SHIFT || error("fresh trial bound is not below -a")
        for n in (4, 6)
            seam = seam_traces(n)
            for g in 1:3
                lo, hi = T[(n, g)]
                (lo < Q(seam[g]) < hi) ||
                    error("dense Lean-form trace at n = $n, twist $g, is outside the table")
            end
        end
        dev = trial_crosscheck()
        dev < 1e-10 || error("trial formula and literal MPS vector disagree by $dev per rung")
        println("PASS (full): nine fresh enclosures strictly inside the table, each with Tr H = 0 and ",
            "Tr H² = 9n·4ⁿ/16; fresh trial energy ", tr.ball, " per rung at L = 64; dense Lean-form ",
            "traces at n = 4, 6 inside the table; trial formula = literal-vector energy at L = 4, 6 ",
            "(deviation $dev)")
    end
    return true
end

end
