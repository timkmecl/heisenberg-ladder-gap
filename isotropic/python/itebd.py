"""iTEBD ground state of the isotropic two-leg ladder as a d=4 rung chain (2-site unit cell, real arithmetic).
Saves MPS tensors A, B (left-lambda absorbed) for the trial state psi_L = Tr(A B A B ...) on even rings."""
import numpy as np, sys
from scipy.linalg import expm

sx = np.array([[0, .5], [.5, 0]]); sy_i = np.array([[0, .5], [-.5, 0]])  # i*S^y real antisymmetric
sz = np.array([[.5, 0], [0, -.5]]); I2 = np.eye(2)
def SS(a, b):  # S.S = XX - (iY)(iY) + ZZ
    return np.kron(a[0], b[0]) - np.kron(a[1], b[1]) + np.kron(a[2], b[2])
S1 = [np.kron(o, I2) for o in (sx, sy_i, sz)]; S2 = [np.kron(I2, o) for o in (sx, sy_i, sz)]
h_rung = SS([sx, sy_i, sz], [sx, sy_i, sz])                     # 4x4 (S1.S2 on one rung)
h_leg = SS(S1, S1) + SS(S2, S2)                                 # 16x16 between rungs (leg1-leg1, leg2-leg2)
h2 = h_leg + 0.5 * (np.kron(h_rung, np.eye(4)) + np.kron(np.eye(4), h_rung))


def itebd(chi, schedule, seed=0):
    rng = np.random.default_rng(seed)
    d = 4
    G = [rng.standard_normal((chi, d, chi)) * 0.1 for _ in range(2)]
    L = [np.ones(chi) / np.sqrt(chi) for _ in range(2)]
    for dt, steps in schedule:
        U = expm(-dt * h2).reshape(d, d, d, d)
        for _ in range(steps):
            for i in (0, 1):
                j = 1 - i
                # theta = L_j G_i L_i G_j L_j
                th = np.einsum('a,asb,b,btc,c->astc', L[j], G[i], L[i], G[j], L[j])
                th = np.einsum('astc,stuv->auvc', th, U)
                ch = th.shape[0]
                X, Y, Z = np.linalg.svd(th.reshape(ch * d, d * ch), full_matrices=False)
                k = min(chi, int(np.sum(Y > 1e-14)))
                X, Y, Z = X[:, :k], Y[:k], Z[:k]
                Y = Y / np.linalg.norm(Y)
                L[i] = Y
                Linv = 1 / L[j]
                G[i] = np.einsum('a,asb->asb', Linv, X.reshape(ch, d, k))
                G[j] = np.einsum('bsc,c->bsc', Z.reshape(k, d, ch), Linv)
    A = np.einsum('a,asb->asb', L[1], G[0])   # left lambda absorbed
    B = np.einsum('a,asb->asb', L[0], G[1])
    return A, B


def energy_density_float(A, B, L):
    """Exact (float) energy per rung of psi_L = Tr(ABAB...) on a ring of L rungs (L even)."""
    def T(X, Y, op=None):  # two-site transfer of cell XY with optional 16x16 operator on the two sites
        XY = np.einsum('asb,btc->astc', X, Y)
        if op is not None:
            XYo = np.einsum('astc,uvst->auvc', XY, op.reshape(4, 4, 4, 4))
        else:
            XYo = XY
        return np.einsum('astc,bstd->abcd', XYo, XY).reshape(X.shape[0] ** 2, -1)
    m = L // 2
    T0 = T(A, B)
    Pm1 = np.linalg.matrix_power(T0, m - 1)
    norm = np.trace(T0 @ Pm1)
    e_in = np.trace(T(A, B, h2) @ Pm1)          # leg A-B + half rungs of A and B
    # bond B -> next A: two-cell transfer with operator between sites 2 and 3
    BA = T(B, A, h2)                            # transfer of (B,A) pair with h2
    # rearrange: cell sequence A B | A B ...; Tr over ring = Tr(A [B A]_op B [A B]^{m-1}) -> use cyclic shift: state is also Tr(BABA...)
    T0s = T(B, A)
    e_out = np.trace(BA @ np.linalg.matrix_power(T0s, m - 1))
    norm_s = np.trace(T0s @ np.linalg.matrix_power(T0s, m - 1))
    return (m * e_in / norm + m * e_out / norm_s) / L


if __name__ == "__main__":
    chi = int(sys.argv[1])
    sched = [(0.2, 300), (0.1, 300), (0.05, 400), (0.02, 600), (0.01, 800), (0.005, 800), (0.002, 1000), (0.001, 1000)]
    A, B = itebd(chi, sched)
    # gauge-normalise so the transfer matrix has spectral radius ~1
    for Lr in (40, 72, 100):
        print(chi, Lr, f"{energy_density_float(A, B, Lr):.10f}", flush=True)
    np.savez(f"mps_chi{chi}.npz", A=A, B=B)
