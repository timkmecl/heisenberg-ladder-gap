"""Rigorous (Arb ball arithmetic) version of the seed + bootstrap step for the isotropic ladder.
Follows Prop. seed60 of the OpenAI 268 paper (initialization.tex) step by step, with:
  - twisted traces enclosed from certified eigenvalue intervals (cert_n{4,6,8}_{1,P,C}.npz),
  - sector moments I,O,N via Lemma 'Sector moments' (proved for the ladder in LADDER_TRANSFER_LEMMA.md),
  - polynomial filters F(x) = x^4 (x^2 - t)^2 on moments 4,6,8 for each sector (I, O, N),
  - capped-mass bounds, temperature raising, dominance, purity bounds, bootstrap hypotheses.
All parameters are exact rationals; every inequality is checked on Arb balls (strict, certified)."""
import numpy as np, flint, json, sys
from fractions import Fraction as Fr
from flint import arb

flint.ctx.prec = 200
Q = lambda f: arb(Fr(f).numerator) / arb(Fr(f).denominator)

# ---- parameters (exact) ----
import argparse
_p = argparse.ArgumentParser()
_p.add_argument("--a", default="115607/100000"); _p.add_argument("--b0", default="11")
_p.add_argument("--rho", default="2"); _p.add_argument("--k", type=int, default=18)
_p.add_argument("--prefix", default="cert_arb_n"); _p.add_argument("--out", default="certified_seed_exact.json")
_args = _p.parse_args()
a = Fr(_args.a)      # certified: E_0(80)/80 <= -1.156085234244 < -a   (trial state, mps_chi32_energy.json)
b0 = Fr(_args.b0)
rho = Fr(_args.rho)
k = _args.k                 # n0 = 2k = 40, trial ring 4k = 80
KS = (4, 6, 8)
TRIAL_E_UPPER = Fr(-1156085234244, 10**12)   # rounded up from the Arb ball upper end (-1.156085234244...)
assert TRIAL_E_UPPER + a < 0 and 4 * k in (56, 72, 80, 88, 96)

def check(cond, msg):
    ok = bool(cond)
    print(("PASS " if ok else "FAIL ") + msg)
    if not ok: sys.exit(1)

def Z(n, g):
    c = np.load(f"{_args.prefix}{n}_{g}.npz")
    lo_e, hi_e = c["lo"], c["hi"]
    # sum exp(-b0 (lambda + a n)) over the eigenvalue list; each lambda in [lo, hi]
    # exp is decreasing: use hi for the lower bound, lo for the upper bound.  Group equal floats to save time.
    B0 = Q(b0); A = Q(a) * n
    def total(vals):
        u, cnt = np.unique(vals, return_counts=True)
        s = arb(0)
        for v, m in zip(u, cnt):
            s += m * (-(B0 * (arb(float(v)) + A))).exp()
        return s
    low, high = total(hi_e), total(lo_e)
    return arb.union(low, high) if hasattr(arb, "union") else (low + high) / 2 + arb(0, ((high - low) / 2).upper())

def ub(x): return x.upper()
def lb(x): return x.lower()

print(f"Parameters: a={a}, b0={b0}, rho={rho}, k={k} (n0={2*k}, trial ring {4*k})")
Zt = {n: {g: Z(n, g) for g in "1PC"} for n in KS}
sec = {}
for n in KS:
    z1, zP, zC = Zt[n]["1"], Zt[n]["P"], Zt[n]["C"]
    sec[n] = dict(I=(z1 + 3 * zP + 8 * zC) / 12, O=(z1 + 3 * zP - 4 * zC) / 12, N=(z1 - zP) / 4)
    print(f"  n={n}: I={sec[n]['I'].str(8)}  O={sec[n]['O'].str(8)}  N={sec[n]['N'].str(8)}")

# ---- filters: F(x) = x^4 (x^2 - t)^2 ; sum over sector list of F(lambda) = t^2 M4 - 2t M6 + M8 ----
FILTER = {"I": (Fr(2002, 1000), Fr(10011, 10000)), "O": None, "N": None}   # (t, radius) filled below
def filter_radius(M, t, v):
    Bv = Q(t) ** 2 * M[4] - 2 * Q(t) * M[6] + M[8]
    Fv = Q(v) ** 4 * (Q(v) ** 2 - Q(t)) ** 2
    return bool(Fv > Bv) and Fr(v) ** 2 > Fr(t), Bv, Fv

def best_filter(M):
    # search rational (t, v) with F(v) > B: minimise v
    best = None
    for t_num in range(5, 300):
        t = Fr(t_num, 100)
        lo, hi = Fr(0), Fr(3)
        # bisection on v over rationals with denominator 10^5
        if not filter_radius(M, t, hi)[0]: continue
        lo = max(lo, Fr(int((float(t) ** 0.5) * 10**5) + 1, 10**5))
        if filter_radius(M, t, lo)[0]: v = lo
        else:
            for _ in range(40):
                mid = Fr(round((lo + hi) / 2 * 10**5), 10**5)
                if mid in (lo, hi): break
                if filter_radius(M, t, mid)[0]: hi = mid
                else: lo = mid
            v = hi
        if best is None or v < best[1]: best = (t, v)
    return best

rad = {}
for S in "ION":
    M = {n: sec[n][S] for n in KS}
    t, v = best_filter(M)
    ok, Bv, Fv = filter_radius(M, t, v)
    check(ok, f"filter {S}: t={t}, every eigenvalue in sector {S} has |lambda| < {v} = {float(v):.6f}  (F(v)-B > {float((Fv-Bv).lower()):.3e})")
    rad[S] = v

# ---- masses at order 8 and capped bounds ----
m8 = {S: ub(sec[8][S]) for S in "ION"}
def capped(S, kk):
    h = Q(rad[S]) ** 8          # each lambda^8 < h
    m = arb(m8[S])
    qn = int(float((m / h).lower()))  # floor of a certified lower bound: any q <= m/h is valid for the capped bound
    r = Fr(kk, 8)
    rem = m - qn * h
    remu = rem.upper() if rem.upper() > 0 else arb(0)
    return qn * h ** Q(r) + (arb(remu) ** Q(r) if remu > 0 else arb(0))
for S in "ION":
    check(m8[S] > 0, f"mass {S}_8 upper bound {float(m8[S]):.6f}")

def sectors_bound(kk):
    A, Bb, C = capped("I", kk), capped("O", kk), capped("N", kk)
    return A + 2 * Bb + 3 * C, A + 2 * Bb
m_, p_ = sectors_bound(k)
q_, _ = sectors_bound(4 * k)
D = ub(m_ ** Q(rho)); E = ub(p_ ** Q(rho))
D, E = arb(D), arb(E)
tau = arb(ub((D + 11 * E) / 12)); tau0 = arb(ub((D + 3 * E) / 4))
print(f"  Z_{k}(b0) <= {float(m_.upper()):.6f},  Z_{k}(b0,P|C) <= {float(p_.upper()):.6f},  Z_{4*k}(b0) <= q = {float(q_.upper()):.6f}")
print(f"  at b = rho*b0 = {float(rho*b0)}:  D = {float(D):.6f}, E = {float(E):.6f}, tau = {float(tau):.6f}, tau0 = {float(tau0):.6f}")

# ---- dominance ----
check(D > tau0, "D > tau0 (needed for the vertex bound)")
t = arb(lb(D ** (-arb(1) / 3)))
check(2 * t > D, f"unique dominant weight: w0 > D^(-1/3) = {float(t):.6f} and 2 w0 > D")
def R(t):
    verts = [(arb(0), arb(0)), (tau - t, arb(0)), (tau - t, tau0 - tau), (arb(0), tau0 - t)]
    vals = []
    for x, y in verts:
        z = D - t - x - y
        vals.append(x * x + y * y / 2 + z * z / 3)
    mx = vals[0]
    for v in vals[1:]: mx = arb(max(mx.upper(), v.upper()))
    return arb(mx.upper())
for it in range(60):
    Rt = R(t)
    if not (Rt * Rt < 1): break
    tn = arb(lb((1 - Rt * Rt) ** (arb(1) / 4)))
    tn = arb(min(tn.lower(), tau.lower())) if tn > tau else tn
    if not (tn > t): break
    t = tn
check(tau - t > 0, f"refined w0 >= t = {float(t):.8f}  (vertices valid: tau - t > 0)")
Rt = R(t)
S_lb = arb(lb((1 + Rt / (t * t)) ** -2))
T_lb = arb(lb((1 + (q_ - 1) ** Q(rho)) ** -2))
check(q_ > 1, "q > 1 (consistent with the trial bound Z_80(b0) > 1)")
print(f"  spatial purity S({2*k}, {float(rho*b0)}) >= {float(S_lb):.6f}")
print(f"  Gibbs purity   T({4*k}, {float(rho*b0)}) >= {float(T_lb):.6f}")

# ---- bootstrap (Prop. 4.4) in exact rationals ----
u0 = Fr(int((1 - min(float(S_lb), float(T_lb))) * 10**6) + 1, 10**6)
check(arb(1) - Q(u0) <= S_lb and arb(1) - Q(u0) <= T_lb, f"seeds S,T >= 1 - u0 with u0 = {u0}")
G = Fr(1, 2) * ((1 - u0) ** -1 + (1 - u0) ** -2 + (1 - u0) ** -3) ** 2
C = Fr(int(G * 10**4) + 1, 10**4)
r = C * u0
check(u0 < Fr(1, 6) and G <= C and r < 1 and C * (1 - 3 * u0) > 3, f"bootstrap hypotheses: G(u0)={float(G):.6f} <= C={C}, r={float(r):.6f} < 1, C(1-3u0)={float(C*(1-3*u0)):.4f} > 3")
gap = (Q(1) / Q(r)).log() / Q(rho * b0)
print(f"\nRESULT: for every even L >= {2*k} rungs, the ground state is unique and gamma_L > {float(gap.lower()):.6f} (ball {gap.str(10)})")
json.dump(dict(a=str(a), b0=str(b0), rho=str(rho), n0=2 * k, trial_L=4 * k, radii={S: str(v) for S, v in rad.items()},
               D=float(D), E=float(E), q=float(q_.upper()), S_lower=float(S_lb), T_lower=float(T_lb), u0=str(u0), C=str(C),
               r=str(r), gap_lower=float(gap.lower())), open(_args.out, "w"), indent=1)
