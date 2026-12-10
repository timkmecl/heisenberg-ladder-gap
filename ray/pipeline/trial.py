"""iTEBD trial state for the ladder with rung coupling J (float, feasibility only).
Prints per-rung leg and rung energies of psi_L = Tr(ABAB...) on L = 64 rungs, so that the trial
energy at any coupling J' is e_leg + J' e_rung (affine). Adapted from python/itebd.py.
   python3 -I trial.py J chi [out.npz]"""
import sys, json, numpy as np
from scipy.linalg import expm
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from itebd_orig import h_rung, h_leg, SS

def h2_of(J):
    return h_leg + 0.5 * J * (np.kron(h_rung, np.eye(4)) + np.kron(np.eye(4), h_rung))

def itebd(chi, schedule, H2, seed=0):
    rng = np.random.default_rng(seed); d = 4
    G = [rng.standard_normal((chi, d, chi)) * 0.1 for _ in range(2)]
    L = [np.ones(chi) / np.sqrt(chi) for _ in range(2)]
    for dt, steps in schedule:
        U = expm(-dt * H2).reshape(d, d, d, d)
        for _ in range(steps):
            for i in (0, 1):
                j = 1 - i
                th = np.einsum('a,asb,b,btc,c->astc', L[j], G[i], L[i], G[j], L[j])
                th = np.einsum('astc,stuv->auvc', th, U)
                ch = th.shape[0]
                X, Y, Z = np.linalg.svd(th.reshape(ch * d, d * ch), full_matrices=False)
                k = min(chi, int(np.sum(Y > 1e-14)))
                X, Y, Z = X[:, :k], Y[:k], Z[:k]
                Y = Y / np.linalg.norm(Y); L[i] = Y; Linv = 1 / L[j]
                G[i] = np.einsum('a,asb->asb', Linv, X.reshape(ch, d, k))
                G[j] = np.einsum('bsc,c->bsc', Z.reshape(k, d, ch), Linv)
    return np.einsum('a,asb->asb', L[1], G[0]), np.einsum('a,asb->asb', L[0], G[1])

def expect(A, B, Lr, op):
    """<op> per rung on the ring of Lr rungs, op a 16x16 two-rung operator summed over all bonds."""
    def T(X, Y, o=None):
        XY = np.einsum('asb,btc->astc', X, Y)
        XYo = XY if o is None else np.einsum('astc,uvst->auvc', XY, o.reshape(4, 4, 4, 4))
        return np.einsum('astc,bstd->abcd', XYo, XY).reshape(X.shape[0] ** 2, -1)
    m = Lr // 2
    T0 = T(A, B); P = np.linalg.matrix_power(T0, m - 1)
    e_in = np.trace(T(A, B, op) @ P) / np.trace(T0 @ P)
    T0s = T(B, A); Ps = np.linalg.matrix_power(T0s, m - 1)
    e_out = np.trace(T(B, A, op) @ Ps) / np.trace(T0s @ Ps)
    return (m * e_in + m * e_out) / Lr

if __name__ == "__main__":
    J, chi = float(sys.argv[1]), int(sys.argv[2])
    sched = [(0.2, 300), (0.1, 300), (0.05, 400), (0.02, 600), (0.01, 800), (0.005, 800), (0.002, 1000), (0.001, 1000)]
    A, B = itebd(chi, sched, h2_of(J))
    rung2 = 0.5 * (np.kron(h_rung, np.eye(4)) + np.kron(np.eye(4), h_rung))
    el, er = expect(A, B, 64, h_leg), expect(A, B, 64, rung2)
    out = dict(J=J, chi=chi, e_leg=el, e_rung=er, e=el + J * er)
    print(json.dumps(out), flush=True)
    if len(sys.argv) > 3: np.savez(sys.argv[3], A=A, B=B)
