"""(1) Magic-basis ladder Hamiltonian H_n(g) = sum_j h_r(j) - sum_links sum_X X(j) X(j+1), with the seam
site-0 factors replaced by R_g X R_g^T for the paper's group elements g = P_x and the cyclic C.
Compare spectra with ed2.py (z-rotation seam twists). (2) Necessary conditions of Lemma 'Sector moments'
on the certified data: sector moments I,O,N >= 0 and log-convex (M6^2 <= M4*M8) at even orders."""
import numpy as np, sys, itertools
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "data", "arb_enclosures")
from ed2 import ladder_spectrum
r2 = np.sqrt(2)
sx = np.array([[0, .5], [.5, 0]]); sy = np.array([[0, -.5j], [.5j, 0]]); sz = np.diag([.5, -.5]); E = np.eye(2)
M = np.array([[1, 1j, 0, 0], [0, 0, 1j, 1], [0, 0, 1j, -1], [1, -1j, 0, 0]]) / r2  # columns = magic basis
tr = lambda X: M.conj().T @ X @ M
A = [np.real_if_close(tr(np.kron(s, E)) / 1j) for s in (sx, sy, sz)]
B = [np.real_if_close(tr(np.kron(E, s)) / 1j) for s in (sx, sy, sz)]
hr = np.real_if_close(tr(sum(np.kron(s, E) @ np.kron(E, s) for s in (sx, sy, sz))))
def su2_of(R):
    w, v = np.linalg.eig(R); n = np.real(v[:, np.argmin(abs(w - 1))]); ang = np.arccos(np.clip((np.trace(R) - 1) / 2, -1, 1))
    if abs(ang) > 1e-12 and abs(ang - np.pi) > 1e-9:
        n = np.array([R[2, 1] - R[1, 2], R[0, 2] - R[2, 0], R[1, 0] - R[0, 1]]) / (2 * np.sin(ang))
    gen = n[0] * sx + n[1] * sy + n[2] * sz
    return np.cos(ang / 2) * E - 2j * np.sin(ang / 2) * gen
def Rg(R):
    U = su2_of(R); return np.real_if_close(M.conj().T @ np.kron(U, U) @ M)
Px = np.diag([1., -1, -1]); Cc = np.array([[0, 0, 1], [1, 0, 0], [0, 1, 0.]])  # C: e_x->e_y->e_z->e_x
def H_magic(n, R):
    d = 4; D = d ** n
    def op(X, j):
        mats = [np.eye(4)] * n; mats[j] = X
        out = mats[0]
        for m_ in mats[1:]: out = np.kron(out, m_)
        return out
    H = sum(op(hr, j) for j in range(n))
    G = Rg(R)
    for j in range(n):
        k = (j + 1) % n
        for X in A + B:
            Xk = G @ X @ G.T if k == 0 else X
            H = H - op(X, j) @ op(Xk, k)
    return H
for n in (4,):
    for name, R, g in (("1", np.eye(3), "1"), ("P_x", Px, "P"), ("C(cyclic)", Cc, "C")):
        e1 = np.sort(np.linalg.eigvalsh(H_magic(n, R))); e2 = np.sort(ladder_spectrum(n, g))
        print(f"n={n} twist {name}: magic-basis spectrum == certified-run spectrum: {np.allclose(e1, e2, atol=1e-10)}")
# (2) sector moment consistency from certified enclosures
a = 1.156085
for b0 in (6.0, 11.5, 16.0):
    sec = {}
    for n in (4, 6, 8):
        Z = {}
        for g in "1PC":
            c = np.load(os.path.join(DATA, f"cert_arb_n{n}_{g}.npz"))
            Z[g] = (np.exp(-b0 * (c["hi"] + a * n)).sum(), np.exp(-b0 * (c["lo"] + a * n)).sum())
        mid = {g: sum(Z[g]) / 2 for g in Z}
        sec[n] = ((mid["1"] + 3 * mid["P"] + 8 * mid["C"]) / 12, (mid["1"] + 3 * mid["P"] - 4 * mid["C"]) / 12, (mid["1"] - mid["P"]) / 4)
    pos = all(x > 0 for n in sec for x in sec[n])
    lc = all(sec[6][i] ** 2 <= sec[4][i] * sec[8][i] for i in range(3))
    print(f"b={b0}: sector moments I,O,N positive at n=4,6,8: {pos}; log-convex (M6^2<=M4 M8): {lc}")
