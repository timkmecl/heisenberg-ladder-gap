"""Rigorous (Arb ball arithmetic) energy of the MPS trial state psi_L = Tr(A B A B ...) on a periodic
ladder ring of L rungs (L even).  The float tensors A, B are taken as exact binary numbers; all further
arithmetic is in 128-bit balls.  Since E_0(L) <= <psi|H_L|psi>/<psi|psi>, the output upper-bounds E_0(L)/L."""
import numpy as np, flint, sys, json
from itebd import h2

flint.ctx.prec = 128


def to_arb(M):
    return flint.arb_mat([[flint.arb(float(x)) for x in row] for row in M])


def kron(X, Y, chi):
    # kron(X,Y) = (X (x) I)(I (x) Y)
    XI = flint.arb_mat(chi * chi, chi * chi); IY = flint.arb_mat(chi * chi, chi * chi)
    for a in range(chi):
        for c in range(chi):
            x = X[a, c]; y = Y[a, c]
            for k in range(chi):
                XI[a * chi + k, c * chi + k] = x
                IY[k * chi + a, k * chi + c] = y
    return XI * IY


def cell_mats(X, Y):
    return {(s, t): to_arb(X[:, s, :]) * to_arb(Y[:, t, :]) for s in range(4) for t in range(4)}


def transfer(C, chi, op=None):
    T = flint.arb_mat(chi * chi, chi * chi)
    for (u, v), Cuv in C.items():
        if op is None:
            K = Cuv
        else:
            K = flint.arb_mat(chi, chi)
            for (s, t), Cst in C.items():
                w = op[u * 4 + v, s * 4 + t]
                if w != 0: K = K + Cst * flint.arb(float(w))
        T = T + kron(Cuv, K, chi)
    return T


def trace(M):
    return sum((M[i, i] for i in range(M.nrows())), flint.arb(0))


def energy_per_rung(A, B, Ls):
    chi = A.shape[0]
    out = {}
    for name, (X, Y) in (("in", (A, B)), ("out", (B, A))):
        C = cell_mats(X, Y)
        T0 = transfer(C, chi); Top = transfer(C, chi, h2)
        for L in Ls:
            m = L // 2
            P = T0 ** (m - 1)
            out[(name, L)] = (trace(Top * P), trace(T0 * P))
    res = {}
    for L in Ls:
        m = L // 2
        e_in, n_in = out[("in", L)]; e_out, n_out = out[("out", L)]
        res[L] = (m * e_in / n_in + m * e_out / n_out) / L
    return res


if __name__ == "__main__":
    f = sys.argv[1]; Ls = [int(x) for x in sys.argv[2].split(",")]
    d = np.load(f); A, B = d["A"], d["B"]
    # rescale (exact powers of two) so the transfer spectral radius is ~1 -- does not change the state
    T = np.einsum('asb,btc,dse,etf->adcf', A, B, A, B).reshape(A.shape[0] ** 2, -1)
    r = max(abs(np.linalg.eigvals(T)))
    sc = 2.0 ** (-np.round(np.log2(r) / 4))
    A = A * sc; B = B * sc
    res = energy_per_rung(A, B, Ls)
    js = {}
    for L, e in res.items():
        print(f"L={L}: E_trial/L in {e}   (upper end {float(e.upper()):.12f})", flush=True)
        js[L] = dict(mid=str(e.mid()), rad=str(e.rad()), upper=float(e.upper()))
    json.dump(js, open(f.replace(".npz", "_energy.json"), "w"), indent=1)
