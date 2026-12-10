"""Arb-verified eigenvalue enclosures for twisted ladder rings (no hand-derived rounding constants).

Hamiltonian: H_n(theta) = sum_j S1j.S2j + sum_{j,a} S_{a,j}.S_{a,j+1}, seam twist theta about z (ed2.py convention).
1. Gauge: V = exp(-i (theta/n) sum_j j S^z_cell(j)) (diagonal unitary) maps the seam twist to a uniform phase
   e^{i theta/n} on every S^+_{a,j} S^-_{a,j+1} (exact unitary equivalence -> identical spectrum).
2. The uniform Hamiltonian commutes with rung translation T; block by S^z (nup) and momentum k = 2 pi m / n.
   Block entries (exact formula): H_{r'r} = sqrt(p_r / p_r') * sum_{s in H|r>, s = T^l r'} h_{sr} e^{i k l}.
   Entries are built as acb balls (exact rationals, sqrt, exp(i*pi*rational)).
3. For each block: float eigh -> (lam, X).  In acb ball arithmetic: E = X^* H X - diag(lam), F = X^* X - I.
   Weyl: lam_i(X^*HX) in lam_i +- ||E||_F.  Ostrowski: lam_i(H) = lam_i(X^*HX)/theta_i, theta_i in [1-eps,1+eps],
   eps = ||F||_F < 1.  All norms are upper bounds of balls; final endpoints rounded outward.
4. Spin flip: the full S^z sectors nup and 2n-nup have equal spectra (spin flip maps H(theta) to conj H(theta)
   in the real S^z basis). At the block level it maps momentum m to -m, so (nup, m) <-> (2n-nup, -m); we reuse
   (nup, m) for (2n-nup, m), which permutes momentum labels but gives exactly the same combined spectrum of the
   sector, the only thing used downstream (audit item B1). Only nup <= n is computed.
Output: cert_arb_n{n}_{g}.npz with lo, hi (sorted per block), plus per-block checkpoints in blocks_arb/."""
import numpy as np, flint, os, sys, time, math
from flint import acb, arb, acb_mat
flint.ctx.prec = 128


def translate(s, n):  # rung j -> j+1 : rotate 2n-bit string left by 2
    N = 2 * n
    return ((s << 2) | (s >> (N - 2))) & ((1 << N) - 1)


def orbit_data(n, nup):
    N = 2 * n
    states = [s for s in range(1 << N) if bin(s).count("1") == nup]
    rep_of, shift_of, period = {}, {}, {}
    for s in states:
        if s in rep_of: continue
        orb = [s]; t = translate(s, n)
        while t != s:
            orb.append(t); t = translate(t, n)
        r = min(orb); p = len(orb)
        # orb[i] = T^i s ; find l with T^l r = state
        i0 = orb.index(r)
        for i, st in enumerate(orb):
            rep_of[st] = r; shift_of[st] = (i - i0) % p
        period[r] = p
    return rep_of, shift_of, period


def H_terms(s, n, phase_num, phase_den):
    """H|s> = sum (coef, target); coef as ('d', real) or ('f', sign) meaning 1/2 e^{i sign*pi*phase} ."""
    N = 2 * n
    out = []
    diag = 0.0
    bonds = [(2 * c, 2 * c + 1, 0) for c in range(n)]  # rung (no phase)
    for c in range(n):
        for leg in (0, 1):
            bonds.append((2 * c + leg, 2 * ((c + 1) % n) + leg, 1))  # leg bond with uniform phase
    for i, j, ph in bonds:
        bi = (s >> i) & 1; bj = (s >> j) & 1
        diag += 0.25 if bi == bj else -0.25
        if bi != bj:
            t = s ^ ((1 << i) | (1 << j))
            # S+_i S-_j term (i: 0->1, j: 1->0) carries e^{+i phi}; its conjugate carries e^{-i phi}
            sign = (1 if (bi == 0 and bj == 1) else -1) if ph else 0
            out.append((sign, t))
    return diag, out


def build_block(n, nup, m, theta_num, theta_den, orbit):
    """theta = pi*theta_num/theta_den ; uniform phase phi = theta/n ; k = 2 pi m / n."""
    rep_of, shift_of, period = orbit
    reps = sorted(r for r, p in period.items() if (m * p) % n == 0)
    idx = {r: i for i, r in enumerate(reps)}
    D = len(reps)
    entries = {}  # (row, col) -> list of (kind, data)
    for r in reps:
        c = idx[r]
        diag, offs = H_terms(r, n, theta_num, theta_den)
        entries.setdefault((c, c), []).append(("d", diag))
        for sign, t in offs:
            rp = rep_of[t]
            if rp not in idx: continue
            l = shift_of[t]
            entries.setdefault((idx[rp], c), []).append(("f", (sign, l, period[r], period[rp])))
    # float and ball versions
    Hf = np.zeros((D, D), complex)
    Hb = acb_mat(D, D)
    pi = arb.pi()
    for (i, j), lst in entries.items():
        vf = 0j; vb = acb(0)
        for kind, dat in lst:
            if kind == "d":
                vf += dat; vb += acb(arb(dat))
            else:
                sign, l, pr, prp = dat
                # angle/pi = sign*theta/(n pi) + 2 m l / n
                num = sign * theta_num * 1 + 2 * m * l * theta_den  # over (n*theta_den)
                den = n * theta_den
                ang_f = math.pi * num / den
                fac_f = math.sqrt(pr / prp)
                vf += 0.5 * fac_f * complex(math.cos(ang_f), math.sin(ang_f))
                ang_b = pi * arb(num) / arb(den)
                fac_b = (arb(pr) / arb(prp)).sqrt()
                vb += acb(arb(1) / 2) * acb(fac_b) * acb(ang_b.cos(), ang_b.sin())
        Hf[i, j] = vf; Hb[i, j] = vb
    return Hf, Hb, D


def frob_upper(Mb, sub_diag=None):
    D = Mb.nrows(); tot = arb(0)
    for i in range(D):
        for j in range(D):
            e = Mb[i, j]
            if sub_diag is not None and i == j: e = e - sub_diag[i]
            tot += e.abs_upper() ** 2 if hasattr(e, "abs_upper") else abs(e) ** 2
    return arb(tot.sqrt().upper())


def enclose(Hf, Hb):
    D = Hf.shape[0]
    assert np.allclose(Hf, Hf.conj().T, atol=1e-13)
    lam, X = np.linalg.eigh(Hf)
    Xb = acb_mat([[acb(complex(x)) for x in row] for row in X])
    XH = Xb.transpose().conjugate()
    F = XH * Xb
    eps = frob_upper(F, [acb(1)] * D)
    M = XH * (Hb * Xb)
    eM = frob_upper(M, [acb(float(l)) for l in lam])
    assert eps < 0.5
    lo = []; hi = []
    one = arb(1)
    for l in lam:
        L = arb(float(l))
        cands = [(L - eM) / (one - eps), (L - eM) / (one + eps), (L + eM) / (one - eps), (L + eM) / (one + eps)]
        lo.append(np.nextafter(float(min(c.lower() for c in cands)), -np.inf))
        hi.append(np.nextafter(float(max(c.upper() for c in cands)), np.inf))
    return np.array(lo), np.array(hi), float(eps.upper()), float(eM.upper())


TW = {"1": (0, 1), "P": (1, 1), "C": (2, 3)}   # theta = pi * num/den

if __name__ == "__main__":
    n = int(sys.argv[1]); gs = sys.argv[2].split(",") if len(sys.argv) > 2 else ["1", "P", "C"]
    os.makedirs("blocks_arb", exist_ok=True)
    for g in gs:
        tn, td = TW[g]; t0 = time.time(); worst = 0.0
        for nup in range(n, -1, -1):
            orbit = orbit_data(n, nup)
            for m in range(n):
                f = f"blocks_arb/n{n}_{g}_nup{nup}_m{m}.npz"
                if os.path.exists(f): continue
                Hf, Hb, D = build_block(n, nup, m, tn, td, orbit)
                if D == 0:
                    np.savez(f, lo=np.zeros(0), hi=np.zeros(0)); continue
                lo, hi, eps, eM = enclose(Hf, Hb)
                np.savez(f, lo=lo, hi=hi, eps=eps, eM=eM)
                worst = max(worst, float((hi - lo).max()))
                if D > 300: print(f"  n={n} g={g} nup={nup} m={m} D={D} eps={eps:.1e} eM={eM:.1e} {time.time()-t0:.0f}s", flush=True)
        LO, HI = [], []
        for nup in range(2 * n + 1):
            src = nup if nup <= n else 2 * n - nup
            for m in range(n):
                d = np.load(f"blocks_arb/n{n}_{g}_nup{src}_m{m}.npz"); LO.append(d["lo"]); HI.append(d["hi"])
        LO = np.concatenate(LO); HI = np.concatenate(HI)
        assert len(LO) == 4 ** n, (len(LO), 4 ** n)
        np.savez(f"cert_arb_n{n}_{g}.npz", lo=LO, hi=HI)
        print(f"n={n} g={g}: {len(LO)} eigenvalues, max width {float((HI-LO).max()):.2e}, {time.time()-t0:.0f}s", flush=True)
