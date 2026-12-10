# Certified, coupling-split trial energy of a two-site-cell MPS on the periodic ladder of L rungs:
#   ⟨H_leg⟩/L and ⟨H_rung⟩/L as Arb balls, so that E_trial(J)/L = e_leg + J e_rung for every J.
# Reuses TrialEnergy.jl (patched CertifiedGaps) for the tensor reading and the transfer algebra.
#
#   julia --project=$CG/code/julia trial_cert.jl A.f64 B.f64 [L=64] [χ=32]   → prints JSON
const CG = get(ENV, "CG", "/home/claude/ext/CertifiedGaps")
include(joinpath(CG, "code/models/heisenberg_ladder_isotropic/src/TrialEnergy.jl"))
using .TrialEnergy, Nemo
import JSON3
const TE = TrialEnergy

"The two-rung terms on (rung u) ⊗ (rung v): both leg bonds, and half of each rung's S₁·S₂."
function h_parts()
    S, I2 = TE.S, TE.I2
    sp(α) = getfield(S, α)
    leg1u(α) = kron(kron(sp(α), I2), kron(I2, I2)); leg1v(α) = kron(kron(I2, I2), kron(sp(α), I2))
    leg2u(α) = kron(kron(I2, sp(α)), kron(I2, I2)); leg2v(α) = kron(kron(I2, I2), kron(I2, sp(α)))
    hleg = sum(leg1u(α) * leg1v(α) + leg2u(α) * leg2v(α) for α in (:x, :y, :z))
    hr = sum(kron(sp(α), sp(α)) for α in (:x, :y, :z)); I4 = kron(I2, I2)
    hrung = (kron(hr, I4) + kron(I4, hr)) .// 2
    @assert all(iszero(imag(x)) for x in hleg) && all(iszero(imag(x)) for x in hrung)
    @assert real.(hleg) + real.(hrung) == TE.h2_exact()          # the split adds up to Lu's h₂ at J = 1
    return real.(hleg), real.(hrung)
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

"Tr(X Y) from the entries, without forming the product (saves one dense Arb matrix)."
function trace_prod(R, X, Y)
    s = R(0)
    for i in 1:nrows(X), j in 1:ncols(X)
        x = X[i, j]; iszero(x) || (s += x * Y[j, i])
    end
    s
end

"m Tr(E_h E^{m−1})/Tr(E^m) for each h, and Tr(E^m). Builds one E_h at a time."
function cell_terms(R, X, Y, hs, m)
    χ = size(X, 1)
    C = Dict((s, t) => TE.arbmat(R, X[:, s, :]) * TE.arbmat(R, Y[:, t, :]) for s in 1:4 for t in 1:4)
    E = zero_matrix(R, χ^2, χ^2)
    for (u, v) in keys(C)
        E += TE.kronm(R, C[(u, v)], C[(u, v)])
    end
    P = E^(m - 1)
    nrm = trace_prod(R, E, P)
    E = nothing; GC.gc()
    vals = Any[]
    for h in hs
        Eh = zero_matrix(R, χ^2, χ^2)
        for (u, v) in keys(C)
            K = zero_matrix(R, χ, χ)
            for (s, t) in keys(C)
                w = h[(u-1)*4+v, (s-1)*4+t]
                iszero(w) || (K += R(QQ(numerator(w), denominator(w))) * C[(s, t)])
            end
            Eh += TE.kronm(R, C[(u, v)], K)
        end
        push!(vals, m * trace_prod(R, Eh, P) / nrm)
        Eh = nothing; GC.gc()
    end
    return vals, nrm
end

function main(args)
    L = length(args) >= 3 ? parse(Int, args[3]) : 64
    χ = length(args) >= 4 ? parse(Int, args[4]) : 32
    R = ArbField(128)
    A, B = TE.read_tensor(args[1], χ), TE.read_tensor(args[2], χ)
    hs = h_parts(); m = L ÷ 2
    (a1, n1), (a2, n2) = cell_terms(R, A, B, hs, m), cell_terms(R, B, A, hs, m)
    (is_positive(n1) && is_positive(n2)) || error("norm balls not positive")
    eleg, erung = (a1[1] + a2[1]) / L, (a1[2] + a2[2]) / L
    out = Dict("L" => L, "chi" => χ, "e_leg" => string(eleg), "e_rung" => string(erung),
        "e_leg_hi" => string(qbound(eleg, true)), "e_leg_lo" => string(qbound(eleg, false)),
        "e_rung_hi" => string(qbound(erung, true)), "e_rung_lo" => string(qbound(erung, false)))
    println(JSON3.write(out))
end
main(ARGS)
