"""Sparse construction + leg-exchange splitting for the two-leg spin-1/2 ladder (bit representation).
Site index: 2c + leg.  Bonds: rung (2c,2c+1); legs (2c,2c+2), (2c+1,2c+3) mod 2n, seam legs twisted."""
import numpy as np, scipy.sparse as sp
from functools import lru_cache
from math import comb


def ladder_H_block(n, theta, nup):
    N = 2 * n
    states = np.array([s for s in range(1 << N) if bin(s).count("1") == nup], dtype=np.int64)
    pos = {int(s): i for i, s in enumerate(states)}
    bonds = [(2 * c, 2 * c + 1, 0.0) for c in range(n)]
    for c in range(n):
        for leg in (0, 1):
            i, j = 2 * c + leg, (2 * ((c + 1) % n) + leg)
            bonds.append((i, j, theta if c == n - 1 else 0.0))
    rows, cols, vals = [], [], []
    diag = np.zeros(len(states))
    for (i, j, th) in bonds:
        bi = (states >> i) & 1; bj = (states >> j) & 1
        diag += np.where(bi == bj, 0.25, -0.25)
        # S+_i S-_j: i down->up (bit 0->1), j up->down; amplitude 1/2 * e^{i th}
        m1 = (bi == 0) & (bj == 1)
        src = np.where(m1)[0]; tgt = states[src] ^ ((1 << i) | (1 << j))
        rows += [pos[int(t)] for t in tgt]; cols += list(src); vals += [0.5 * np.exp(1j * th)] * len(src)
        m2 = (bi == 1) & (bj == 0)
        src = np.where(m2)[0]; tgt = states[src] ^ ((1 << i) | (1 << j))
        rows += [pos[int(t)] for t in tgt]; cols += list(src); vals += [0.5 * np.exp(-1j * th)] * len(src)
    H = sp.csr_matrix((vals, (rows, cols)), shape=(len(states),) * 2) + sp.diags(diag)
    return H, states, pos


def legswap(s, n):
    even = 0x5555555555555555 & ((1 << 2 * n) - 1)
    return ((s & even) << 1) | ((s >> 1) & even)


def split_legswap(H, states, pos, n):
    """Return (H_even, H_odd) in leg-swap symmetrised bases."""
    out = []
    for sign in (1, -1):
        seen = set(); cols = []
        for i, s in enumerate(states):
            s = int(s)
            if s in seen: continue
            t = legswap(s, n); seen.add(s); seen.add(t)
            if t == s:
                if sign == 1: cols.append(([pos[s]], [1.0]))
            else:
                cols.append(([pos[s], pos[t]], [1 / np.sqrt(2), sign / np.sqrt(2)]))
        r = []; c = []; v = []
        for k, (ii, vv) in enumerate(cols):
            r += ii; c += [k] * len(ii); v += vv
        B = sp.csr_matrix((v, (r, c)), shape=(len(states), len(cols)))
        out.append((B.conj().T @ H @ B).toarray())
    return out


@lru_cache(maxsize=None)
def ladder_spectrum(n, g):
    theta = {"1": 0.0, "P": np.pi, "C": 2 * np.pi / 3}[g]
    ev = []
    for nup in range(2 * n + 1):
        H, states, pos = ladder_H_block(n, theta, nup)
        for M in split_legswap(H, states, pos, n):
            if M.shape[0] == 0: continue
            M = M.real if np.abs(M.imag).max() < 1e-14 else M
            ev.append(np.linalg.eigvalsh(M))
    e = np.concatenate(ev)
    assert len(e) == 4 ** n, (len(e), 4 ** n)
    return e


if __name__ == "__main__":
    import time
    for n in (4, 6, 8):
        t = time.time()
        for g in ("1", "P", "C"):
            e = ladder_spectrum(n, g)
            np.save(f"spec_n{n}_{g}.npy", e)
        print(n, "E0/rung (untwisted) =", ladder_spectrum(n, "1").min() / n, f"{time.time()-t:.0f}s", flush=True)
