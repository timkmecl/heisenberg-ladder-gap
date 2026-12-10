"""Second implementation of the ray's grid inputs, part 1: Arb eigenvalue enclosures of the twisted ladder
    H_n(θ; K, J) = J Σ_j S_{1,j}·S_{2,j} + K Σ_{j,a} S_{a,j}·S_{a,j+1}   (seam twist θ about z on the closing leg bonds),
for rational couplings K (legs) and J (rungs). Written from the definitions; it adapts the method of the
J⊥ = 1 second implementation (`python/arb_enclose.py`) and shares no code with the Julia pipeline.

Method (as in arb_enclose.py): gauge the seam twist to a uniform phase e^{iθ/n} on every S⁺S⁻ leg hop
(unitary, same spectrum); block by S^z (nup) and rung momentum k = 2πm/n; build each block exactly as an acb
matrix and in floating point; float eigh → (λ, X); then in ball arithmetic F = X*X − I and a bound on
‖E‖, E = X*HX − diag λ, and Weyl + Ostrowski give λ_i(H) ∈ [(λ_i − ‖E‖)/(1 ± ‖F‖)]. Unlike arb_enclose.py,
‖E‖ is bounded through the residual H̃X − XΛ (two dense ball products per block instead of three; see
`enclose`), which halves the run time at n = 8. Spin flip: (nup, m) and (2n − nup, ·) have the
same combined sector spectrum, so only nup ≤ n is computed.

    python3 -I spectra.py n twist K J [outdir]     twist ∈ {1, P, C}; K, J rationals like 1, 27/25, -1/50
Writes outdir/spec_n{n}_{twist}_K{K}_J{J}.npz (lo, hi of all 4ⁿ eigenvalues); per-block checkpoints in
outdir/blocks/ so an interrupted run resumes."""
import numpy as np, flint, os, sys, time, math
from fractions import Fraction
from flint import acb, arb, acb_mat
flint.ctx.prec = 128

TW = {"1": (0, 1), "P": (1, 1), "C": (2, 3)}   # θ = π·num/den


def tag(q):
    q = Fraction(q)
    s = f"{q.numerator}" if q.denominator == 1 else f"{q.numerator}_{q.denominator}"
    return s.replace("-", "m")


def translate(s, n):  # rung j -> j+1: rotate the 2n-bit string left by 2
    N = 2 * n
    return ((s << 2) | (s >> (N - 2))) & ((1 << N) - 1)


def orbit_data(n, nup):
    N = 2 * n
    states = [s for s in range(1 << N) if bin(s).count("1") == nup]
    rep_of, shift_of, period = {}, {}, {}
    for s in states:
        if s in rep_of:
            continue
        orb = [s]; t = translate(s, n)
        while t != s:
            orb.append(t); t = translate(t, n)
        r = min(orb); p = len(orb); i0 = orb.index(r)
        for i, st in enumerate(orb):          # orb[i] = T^i s, so state = T^((i - i0) mod p) r
            rep_of[st] = r; shift_of[st] = (i - i0) % p
        period[r] = p
    return rep_of, shift_of, period


def H_terms(s, n):
    """H|s> for unit couplings: returns (diag_rung, diag_leg, [(kind, sign, target)]) with kind 'r' (rung hop,
    no phase) or 'l' (leg hop, phase sign ±1: S⁺_i S⁻_j with i the site that goes 0 → 1 gets e^{+iφ})."""
    dr = 0.0; dl = 0.0; offs = []
    bonds = [(2 * c, 2 * c + 1, "r") for c in range(n)]
    for c in range(n):
        for leg in (0, 1):
            bonds.append((2 * c + leg, 2 * ((c + 1) % n) + leg, "l"))
    for i, j, kind in bonds:
        bi = (s >> i) & 1; bj = (s >> j) & 1
        d = 0.25 if bi == bj else -0.25
        if kind == "r":
            dr += d
        else:
            dl += d
        if bi != bj:
            t = s ^ ((1 << i) | (1 << j))
            sign = 0 if kind == "r" else (1 if (bi == 0 and bj == 1) else -1)
            offs.append((kind, sign, t))
    return dr, dl, offs


def build_block(n, nup, m, tn, td, K, J, orbit):
    rep_of, shift_of, period = orbit
    reps = sorted(r for r, p in period.items() if (m * p) % n == 0)
    idx = {r: i for i, r in enumerate(reps)}
    D = len(reps)
    Kf, Jf = float(K), float(J)
    Kb, Jb = arb(K.numerator) / K.denominator, arb(J.numerator) / J.denominator
    pi = arb.pi()
    Hf = np.zeros((D, D), complex)
    Hb = acb_mat(D, D)
    acc_f = {}; acc_b = {}
    for r in reps:
        c = idx[r]
        dr, dl, offs = H_terms(r, n)
        acc_f[(c, c)] = acc_f.get((c, c), 0) + Jf * dr + Kf * dl
        acc_b[(c, c)] = acc_b.get((c, c), acb(0)) + acb(Jb * arb(dr) + Kb * arb(dl))
        for kind, sign, t in offs:
            rp = rep_of[t]
            if rp not in idx:
                continue
            l = shift_of[t]; pr, prp = period[r], period[rp]
            # angle/π = sign·θ/(nπ) + 2 m l / n, θ = π tn/td
            num = sign * tn + 2 * m * l * td; den = n * td
            cf = Jf if kind == "r" else Kf
            cb = Jb if kind == "r" else Kb
            ang_f = math.pi * num / den
            vf = 0.5 * cf * math.sqrt(pr / prp) * complex(math.cos(ang_f), math.sin(ang_f))
            ang_b = pi * arb(num) / arb(den)
            vb = acb(cb / 2) * acb((arb(pr) / arb(prp)).sqrt()) * acb(ang_b.cos(), ang_b.sin())
            key = (idx[rp], c)
            acc_f[key] = acc_f.get(key, 0) + vf
            acc_b[key] = acc_b.get(key, acb(0)) + vb
    for (i, j), v in acc_f.items():
        Hf[i, j] = v
    for (i, j), v in acc_b.items():
        Hb[i, j] = v
    return Hf, Hb, D


def frob_upper(Mb, sub_diag=None):
    D = Mb.nrows(); tot = arb(0)
    for i in range(D):
        for j in range(D):
            e = Mb[i, j]
            if sub_diag is not None and i == j:
                e = e - sub_diag[i]
            u = abs(e).upper()          # exact upper bound (a ball around 0 would make sqrt NaN)
            tot += u * u
    return arb(tot.sqrt().upper())


def enclose(Hf, Hb):
    """Eigenvalue enclosures of the Hermitian block Hb (acb balls) from a float eigendecomposition of Hf.

    With X the float eigenvectors (exact dyadic numbers), Λ = diag λ, F = X*X − I and E = X*HX − Λ:
      * Ostrowski: λ_i(H) = λ_i(X*HX)/θ_i with θ_i ∈ [1 − ‖F‖, 1 + ‖F‖] (needs ‖F‖ < 1);
      * Weyl: |λ_i(X*HX) − λ_i| ≤ ‖E‖.
    ‖E‖ is bounded without a third dense product: E = X*(HX − XΛ) + FΛ, and HX − XΛ = R + ΔH X with
    R = H̃X − XΛ (H̃ = the float block, exact dyadic) and ΔH = H − H̃ (entrywise radius bound), so
      ‖E‖_F ≤ ‖X‖₂ (‖R‖_F + ‖ΔH‖_F ‖X‖₂) + ‖F‖_F max|λ|,  ‖X‖₂² ≤ 1 + ‖F‖_F."""
    D = Hf.shape[0]
    assert np.allclose(Hf, Hf.conj().T, atol=1e-12)
    lam, X = np.linalg.eigh(Hf)
    Xb = acb_mat([[acb(complex(x)) for x in row] for row in X])
    XH = Xb.transpose().conjugate()
    eps = frob_upper(XH * Xb, [acb(1)] * D)
    del XH                                     # lowers the peak memory (about 2.5 GB at n = 8)
    assert eps < 0.5
    # ΔH = H − H̃, entrywise (Hb is sparse in practice; loop over all entries for simplicity)
    dH = arb(0)
    for i in range(D):
        for j in range(D):
            e = Hb[i, j] - acb(complex(Hf[i, j]))
            u = abs(e).upper()
            dH += u * u
    dH = arb(dH.sqrt().upper())
    Ht = acb_mat([[acb(complex(x)) for x in row] for row in Hf])
    R = Ht * Xb
    del Ht
    lamb = [acb(float(l)) for l in lam]
    tot = arb(0)
    for i in range(D):
        for j in range(D):
            u = abs(R[i, j] - Xb[i, j] * lamb[j]).upper()
            tot += u * u
    nR = arb(tot.sqrt().upper())
    nX = arb((arb(1) + eps).sqrt().upper())
    lmax = arb(float(np.nextafter(np.abs(lam).max(), np.inf)))
    eM = arb((nX * (nR + dH * nX) + eps * lmax).upper())
    one = arb(1); lo = []; hi = []
    for l in lam:
        L = arb(float(l))
        c = [(L - eM) / (one - eps), (L - eM) / (one + eps), (L + eM) / (one - eps), (L + eM) / (one + eps)]
        lo.append(np.nextafter(float(min(x.lower() for x in c)), -np.inf))
        hi.append(np.nextafter(float(max(x.upper() for x in c)), np.inf))
    return np.array(lo), np.array(hi), float(eps.upper()), float(eM.upper())


def spectrum(n, g, K, J, outdir="."):
    K, J = Fraction(K), Fraction(J)
    name = f"spec_n{n}_{g}_K{tag(K)}_J{tag(J)}"
    final = os.path.join(outdir, name + ".npz")
    if os.path.exists(final):
        return final
    bdir = os.path.join(outdir, "blocks"); os.makedirs(bdir, exist_ok=True)
    tn, td = TW[g]; t0 = time.time()
    for nup in range(n, -1, -1):
        orbit = None
        for m in range(n):
            f = os.path.join(bdir, f"{name}_nup{nup}_m{m}.npz")
            if os.path.exists(f):
                continue
            if orbit is None:
                orbit = orbit_data(n, nup)
            Hf, Hb, D = build_block(n, nup, m, tn, td, K, J, orbit)
            if D == 0:
                np.savez(f, lo=np.zeros(0), hi=np.zeros(0)); continue
            lo, hi, eps, eM = enclose(Hf, Hb)
            np.savez(f, lo=lo, hi=hi, eps=eps, eM=eM)
            if D > 300:
                print(f"  {name} nup={nup} m={m} D={D} eps={eps:.1e} eM={eM:.1e} {time.time()-t0:.0f}s", flush=True)
    LO, HI = [], []
    for nup in range(2 * n + 1):
        src = nup if nup <= n else 2 * n - nup
        for m in range(n):
            with np.load(os.path.join(bdir, f"{name}_nup{src}_m{m}.npz")) as d:   # closes the file (Windows)
                LO.append(d["lo"]); HI.append(d["hi"])
    LO = np.concatenate(LO); HI = np.concatenate(HI)
    assert len(LO) == 4 ** n, (len(LO), 4 ** n)
    np.savez(final, lo=LO, hi=HI)
    print(f"{name}: {len(LO)} eigenvalues, max width {float((HI-LO).max()):.2e}, {time.time()-t0:.0f}s", flush=True)
    for nup in range(n + 1):
        for m in range(n):
            os.remove(os.path.join(bdir, f"{name}_nup{nup}_m{m}.npz"))
    return final


if __name__ == "__main__":
    n, g, K, J = int(sys.argv[1]), sys.argv[2], sys.argv[3], sys.argv[4]
    spectrum(n, g, K, J, sys.argv[5] if len(sys.argv) > 5 else ".")
