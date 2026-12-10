"""Second implementation of the ray's trial inputs: Arb values of ⟨H_leg⟩/L and ⟨H_rung⟩/L for the MPS
trial state ψ_L = Tr(A B A B ⋯) on the periodic ladder of L = 64 rungs (two-rung unit cell, χ = 32).
Written from the definitions; it extends `python/trial_energy.py` (the J⊥ = 1 second implementation) to the
two coupling parts and shares no code with the Julia pipeline (`trial_cert.jl`).

The tensors are read from the raw little-endian float64 files `mps_*_A.f64`, `mps_*_B.f64` (C order, shape
(χ, 4, χ)) that the Julia certificate used; floats are exact dyadic numbers, all further arithmetic is in
128-bit balls. For a two-rung operator h on the bond (2c, 2c+1) ("in") or (2c+1, 2c+2) ("out"),
⟨Σ_bonds h⟩/L = (m Tr(T_h T^{m-1})/Tr(T^m) |_in + same |_out)/L, m = L/2. Leg part: h_leg (both leg bonds);
rung part: (h_rung ⊗ 1 + 1 ⊗ h_rung)/2 (each rung is shared by one in-cell and one out-cell).

    python3 -I trials.py A.f64 B.f64 [L=64] [chi=32]       → prints JSON {e_leg, e_rung, ..._lo/_hi}"""
import numpy as np, flint, sys, json
from flint import arb, arb_mat
flint.ctx.prec = 128

sx = np.array([[0, .5], [.5, 0]]); syi = np.array([[0, .5], [-.5, 0]])   # i·S^y, real
sz = np.array([[.5, 0], [0, -.5]]); I2 = np.eye(2)


def SS(a, b):   # S·S = S^x S^x − (iS^y)(iS^y) + S^z S^z, exact in binary
    return np.kron(a[0], b[0]) - np.kron(a[1], b[1]) + np.kron(a[2], b[2])


S1 = [np.kron(o, I2) for o in (sx, syi, sz)]; S2 = [np.kron(I2, o) for o in (sx, syi, sz)]
h_rung = SS([sx, syi, sz], [sx, syi, sz])                    # S₁·S₂ on one rung (4×4)
h_leg = SS(S1, S1) + SS(S2, S2)                              # two leg bonds between rungs u, v (16×16)
h_rung2 = 0.5 * (np.kron(h_rung, np.eye(4)) + np.kron(np.eye(4), h_rung))
assert np.allclose(np.linalg.eigvalsh(h_rung), [-0.75, 0.25, 0.25, 0.25])


def read(path, chi):
    v = np.fromfile(path, dtype="<f8")
    assert v.size == chi * 4 * chi
    return v.reshape(chi, 4, chi)


def to_arb(M):
    return arb_mat([[arb(float(x)) for x in row] for row in M])


def transfer(C, chi, op=None):
    """T[(a,k),(c,l)] = Σ_{uv} C_uv[a,c] K_uv[k,l], K_uv = C_uv (norm) or Σ_st op[uv,st] C_st, as one product
    U·V with U[(a,c), uv] = C_uv[a,c], V[uv, (k,l)] = K_uv[k,l], then an index permutation."""
    keys = [(u, v) for u in range(4) for v in range(4)]
    Ks = {}
    for (u, v) in keys:
        if op is None:
            Ks[(u, v)] = C[(u, v)]
        else:
            K = arb_mat(chi, chi)
            for (s, t) in keys:
                w = op[u * 4 + v, s * 4 + t]
                if w != 0:
                    K = K + C[(s, t)] * arb(float(w))
            Ks[(u, v)] = K
    U = arb_mat(chi * chi, 16); V = arb_mat(16, chi * chi)
    for q, key in enumerate(keys):
        Cq = C[key]; Kq = Ks[key]
        for a in range(chi):
            for c in range(chi):
                U[a * chi + c, q] = Cq[a, c]
                V[q, a * chi + c] = Kq[a, c]
    W = U * V                                              # W[(a,c),(k,l)]
    T = arb_mat(chi * chi, chi * chi)
    for a in range(chi):
        for c in range(chi):
            row = a * chi + c
            for k in range(chi):
                for l in range(chi):
                    T[a * chi + k, c * chi + l] = W[row, k * chi + l]
    return T


def trace(M):
    return sum((M[i, i] for i in range(M.nrows())), arb(0))


def parts(A, B, L):
    chi = A.shape[0]; m = L // 2
    acc = {"leg": arb(0), "rung": arb(0)}
    for X, Y in ((A, B), (B, A)):
        C = {(s, t): to_arb(X[:, s, :]) * to_arb(Y[:, t, :]) for s in range(4) for t in range(4)}
        T0 = transfer(C, chi)
        P = T0 ** (m - 1)
        nrm = trace(T0 * P)
        for name, op in (("leg", h_leg), ("rung", h_rung2)):
            acc[name] += arb(m) * trace(transfer(C, chi, op) * P) / nrm
    return acc["leg"] / L, acc["rung"] / L


if __name__ == "__main__":
    fA, fB = sys.argv[1], sys.argv[2]
    L = int(sys.argv[3]) if len(sys.argv) > 3 else 64
    chi = int(sys.argv[4]) if len(sys.argv) > 4 else 32
    A, B = read(fA, chi), read(fB, chi)
    # rescale by an exact power of two (does not change ψ) to keep the transfer spectral radius near 1
    T = np.einsum('asb,btc,dse,etf->adcf', A, B, A, B).reshape(chi ** 2, -1)
    sc = 2.0 ** (-np.round(np.log2(max(abs(np.linalg.eigvals(T)))) / 4))
    el, er = parts(A * sc, B * sc, L)
    print(json.dumps(dict(L=L, chi=chi, e_leg=str(el), e_rung=str(er), e_leg_hi=float(el.upper()),
                          e_rung_hi=float(er.upper()), e_leg_lo=float(el.lower()),
                          e_rung_lo=float(er.lower()))), flush=True)
