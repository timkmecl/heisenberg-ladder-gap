"""
    TrialEnergy

Rigorous upper bound on E₀(L) of the periodic two-leg spin-½ Heisenberg ladder (J_leg = J_rung = 1)
from the uniform two-site-cell matrix-product state

    ψ_L = Σ_σ Tr(A^{σ₁} B^{σ₂} ⋯ A^{σ_{L−1}} B^{σ_L}) |σ₁ ⋯ σ_L⟩,

rung basis |↑↑⟩, |↑↓⟩, |↓↑⟩, |↓↓⟩ (leg 1 is the left tensor factor). The tensor entries are IEEE
doubles, i.e. exact dyadic rationals, converted exactly to Arb balls; every later operation is
ball arithmetic (Nemo). With m = L/2 cells, E = Σ_{s,t} C_{st} ⊗ C_{st} (C_{st} = A^s B^t, all
real) and E_h = Σ ⟨uv|h₂|st⟩ C_{uv} ⊗ C_{st},

    ⟨ψ|H|ψ⟩/⟨ψ|ψ⟩ = m Tr(E_h E^{m−1})/Tr(E^m) + m Tr(E'_h E'^{m−1})/Tr(E'^m),

where the primed quantities use the shifted cell (B, A) and h₂ is a two-rung term: both leg bonds
plus half of each rung's S₁·S₂. By the variational principle the result bounds E₀(L) from above.
"""
module TrialEnergy

using Nemo

const S = (x = [0 1; 1 0] .// 2, y = [0 -im; im 0] .// 2, z = [1 0; 0 -1] .// 2)
const I2 = [1 0; 0 1] .// 1

dot_exchange(P, Q) = sum(kron(P(α), Q(α)) for α in (:x, :y, :z))

"Two-rung term h₂ on (rung u) ⊗ (rung v), each rung = leg1 ⊗ leg2; exact Gaussian rationals."
function h2_exact()
    sp(α) = getfield(S, α)
    leg1u(α) = kron(kron(sp(α), I2), kron(I2, I2))
    leg1v(α) = kron(kron(I2, I2), kron(sp(α), I2))
    leg2u(α) = kron(kron(I2, sp(α)), kron(I2, I2))
    leg2v(α) = kron(kron(I2, I2), kron(I2, sp(α)))
    hleg = sum(leg1u(α) * leg1v(α) + leg2u(α) * leg2v(α) for α in (:x, :y, :z))
    hr = sum(kron(sp(α), sp(α)) for α in (:x, :y, :z))
    I4 = kron(I2, I2)
    h = hleg + (kron(hr, I4) + kron(I4, hr)) .// 2
    @assert all(iszero(imag(x)) for x in h)
    return real.(h)                                      # 16×16 Rational
end

"Read a χ×4×χ tensor stored as raw little-endian Float64 in C order (NumPy layout)."
function read_tensor(path, χ = 32)
    v = Vector{Float64}(undef, χ * 4 * χ)
    read!(path, v)
    return permutedims(reshape(v, χ, 4, χ), (3, 2, 1))     # → [a, s, b]
end

function arbmat(R, X::AbstractMatrix{Float64})
    M = zero_matrix(R, size(X)...)
    for i in axes(X, 1), j in axes(X, 2)
        M[i, j] = R(X[i, j])                             # exact: a double is a dyadic rational
    end
    return M
end

function kronm(R, X, Y)
    n = nrows(X)
    K = zero_matrix(R, n * n, n * n)
    for a in 1:n, c in 1:n
        x = X[a, c]
        iszero(x) && continue
        for b in 1:n, d in 1:n
            K[(a-1)*n+b, (c-1)*n+d] = x * Y[b, d]
        end
    end
    return K
end

trace(M) = sum(M[i, i] for i in 1:nrows(M))

"Energy contribution of the cells (X, Y) at m cells: m Tr(E_h E^{m−1}) / Tr(E^m), and Tr(E^m)."
function cell_term(R, X, Y, h, m)
    χ = size(X, 1)
    C = Dict((s, t) => arbmat(R, X[:, s, :]) * arbmat(R, Y[:, t, :]) for s in 1:4 for t in 1:4)
    E = zero_matrix(R, χ^2, χ^2)
    Eh = zero_matrix(R, χ^2, χ^2)
    for (u, v) in keys(C)
        E += kronm(R, C[(u, v)], C[(u, v)])
        K = zero_matrix(R, χ, χ)
        for (s, t) in keys(C)
            w = h[(u-1)*4+v, (s-1)*4+t]
            iszero(w) || (K += R(QQ(numerator(w), denominator(w))) * C[(s, t)])
        end
        Eh += kronm(R, C[(u, v)], K)
    end
    P = E^(m - 1)
    num, nrm = trace(Eh * P), trace(E * P)
    return m * num / nrm, nrm
end

"""
    energy_per_rung(Apath, Bpath, L; prec = 128) -> (e, norm_in, norm_out)

Ball enclosure of ⟨ψ_L|H_L|ψ_L⟩/(L ⟨ψ_L|ψ_L⟩) and the two norm balls (which must be positive).
"""
function energy_per_rung(Apath, Bpath, L; prec = 128)
    R = ArbField(prec)
    A, B = read_tensor(Apath), read_tensor(Bpath)
    # Arb exponents are unbounded, so no rescaling of A, B is needed (it would not change ψ).
    h = h2_exact()
    m = L ÷ 2
    ein, nin = cell_term(R, A, B, h, m)
    eout, nout = cell_term(R, B, A, h, m)
    return (ein + eout) / L, nin, nout
end

end
