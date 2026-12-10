"""Independent checker of the ray certificate (Section 9 of the paper).

    python3 -I check_ray.py ray_certificate.json

Written from the statements in the paper, not from the Julia code that produced the certificate. Exact
rational arithmetic (fractions.Fraction) throughout; Arb balls (python-flint) only to compare rationals
with exp(rational) and log(rational), where a comparison counts only if it is certain.

Trusted inputs (checked elsewhere): the enclosures `grid_logZ` of log Tr e^{-b H_n(g; x)} at the grid points
(verified spectra) and the trial bounds `trial` (Arb evaluation of one MPS). For every interval this script
verifies:
  1. the interval table, by Corollary (interval table) from the four grid enclosures and the affine shift;
  2. the trial hypothesis (ii) of Proposition (interval seed), at both ends;
  3. hypotheses (a), (b), (d) of Proposition (seed) from the table alone, with the filter lemma in its
     general form (F(x) = x^{2a} q(x)^2, F(v) > B, all Taylor coefficients of F at v nonnegative);
  4. the four items of Theorem (chain criterion) for the seed defects, with beta = rho b;
  5. claimed gap < log(r)/beta;
and finally that the intervals cover J in [1, 3] and eps in [0, 1/3] without holes.
"""
import json, sys
from fractions import Fraction as Fr
import flint

flint.ctx.prec = 256
q = lambda s: Fr(str(s).replace('//', '/'))
dbl = lambda s: Fr(float(s))          # enclosure endpoints are IEEE doubles, stored as their repr
arbq = lambda x: flint.arb(flint.fmpq(x.numerator, x.denominator))

# sector inversion (Lemma "sector moments"): I, O, N as combinations of Z, Z_P, Z_C
INV = [(Fr(1, 12), Fr(3, 12), Fr(8, 12)), (Fr(1, 12), Fr(3, 12), Fr(-4, 12)), (Fr(1, 4), Fr(-1, 4), Fr(0))]
MULT = (1, 2, 3)


class Fail(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise Fail(msg)


# ---------------------------------------------------------------- 1. interval table (Corollary)
def interval_logbox(xm, x0, x1, xp, Pm, P0, P1, Pp, c, a0, a1):
    """[Lambda, U] for phi(x) - c alpha(x) on [x0, x1]; P* = (lo, hi) enclosures of phi at the four points."""
    al = lambda x: a0 + a1 * x
    U = max(P0[1] - c * al(x0), P1[1] - c * al(x1))
    sl = (P0[0] - Pm[1]) / (x0 - xm)                 # slope of lambda_-
    sr = -(P1[0] - Pp[1]) / (xp - x1)                # slope of lambda_+
    lam_m = lambda x: P0[0] + sl * (x - x0)
    lam_p = lambda x: P1[0] + sr * (x - x1)
    f = lambda x: max(lam_m(x), lam_p(x)) - c * al(x)
    cand = [x0, x1]
    if sl != sr:
        xx = (P1[0] - sr * x1 - P0[0] + sl * x0) / (sl - sr)
        if x0 < xx < x1:
            cand.append(xx)
    return min(f(x) for x in cand), U


def check_table(iv):
    b = q(iv['b']); x0, x1, xm, xp = (q(iv[k]) for k in ('x0', 'x1', 'x_left', 'x_right'))
    need(xm < x0 < x1 < xp, "grid order")
    a0, a1 = q(iv['shift']['a0']), q(iv['shift']['a1'])
    G = iv['grid_logZ']
    gp = {k: {x: tuple(dbl(e) for e in G[_key(x, G)][k]) for x in (xm, x0, x1, xp)} for k in iv['table']}
    for k, (zlo, zhi) in iv['table'].items():
        n = int(k.split('_')[0])
        zlo, zhi = q(zlo), q(zhi)
        need(0 < zlo <= zhi, f"table {k} order")
        for x in (xm, x0, x1, xp):
            need(gp[k][x][0] <= gp[k][x][1], f"enclosure order {k} at {x}")
        L, U = interval_logbox(xm, x0, x1, xp, gp[k][xm], gp[k][x0], gp[k][x1], gp[k][xp], b * n, a0, a1)
        need(L <= U, f"empty box {k}")
        need(bool(arbq(L).exp() >= arbq(zlo)), f"table {k}: lower end not below exp(Lambda)")
        need(bool(arbq(U).exp() <= arbq(zhi)), f"table {k}: upper end not above exp(U)")


def _key(x, G):
    for k in G:
        if q(k) == x:
            return k
    raise Fail(f"no grid enclosure at {x}")


# ---------------------------------------------------------------- 2. trial hypothesis
def check_trial(iv):
    x0, x1 = q(iv['x0']), q(iv['x1'])
    el, er = q(iv['trial']['e_leg_hi']), q(iv['trial']['e_rung_hi'])
    c0, c1 = (er, el) if iv['mode'] == 'eps' else (el, er)     # energy per rung = c0 + x c1 (x >= 0)
    a0, a1 = q(iv['shift']['a0']), q(iv['shift']['a1'])
    need(x0 >= 0 if iv['mode'] == 'eps' else x0 > 0, "interval must lie in x >= 0 (eps) or x > 0 (J)")
    for x in (x0, x1):
        need(c0 + x * c1 < -(a0 + a1 * x), f"trial condition at {x}")


# ---------------------------------------------------------------- 3. seed hypotheses (Prop. seed)
def sector_bounds(T, s, n):
    """(lower, upper) of the sector moment X_n from the table, by the signed inversion."""
    key = lambda g: f"{n}_{g}"
    if key(1) not in T:
        return None
    lo = hi = Fr(0)
    for g in (1, 2, 3):
        w = INV[s][g - 1]
        zl, zh = T[key(g)]
        lo += w * (zl if w > 0 else zh)
        hi += w * (zh if w > 0 else zl)
    return lo, hi


def polymul(a, b):
    r = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def taylor_at(p, v):
    """Taylor coefficients of the polynomial p (coefficient list, p[d] of x^d) at x = v."""
    from math import comb
    n = len(p)
    return [sum(p[d] * comb(d, k) * v ** (d - k) for d in range(k, n)) for k in range(n)]


def filter_ok(T, s, f):
    """General filter lemma: F(x) = x^{2a} q(x)^2 (q even), sum_i F(x_i) <= B (from the table), F(v) > B and
    F nondecreasing on [v, inf) (all Taylor coefficients at v >= 0)  ==>  |x_i| < v for every sector entry."""
    a, qc, v = f['a'], [q(c) for c in f['qcoeffs']], q(f['v'])
    need(all(qc[i] == 0 for i in range(1, len(qc), 2)), "filter q must be even")
    F = [Fr(0)] * (2 * a) + polymul(qc, qc)
    B = Fr(0)
    for d, c in enumerate(F):
        if c == 0:
            continue
        need(d % 2 == 0, "odd filter degree")
        sb = sector_bounds(T, s, d)
        need(sb is not None, f"filter needs moment order {d}, not in the table")
        B += c * (sb[1] if c > 0 else sb[0])
    need(v > 0, "cap must be positive")
    Fv = sum(c * v ** d for d, c in enumerate(F))
    need(Fv > B, f"filter sector {s}: F(v) <= B")
    need(all(c >= 0 for c in taylor_at(F, v)), f"filter sector {s}: F not monotone beyond v")
    return v


def capped(m, h, rho):
    """Lemma (capped masses) with the admissible integer q_C = 0 (m <= h) or 1 (h < m)."""
    need(m >= 0 and h > 0, "capped: signs")
    return m ** rho if m <= h else h ** rho + (m - h) ** rho


def R_of(D, tau, tau0, th):
    V = [(Fr(0), Fr(0)), (tau - th, Fr(0)), (tau - th, tau0 - tau), (Fr(0), tau0 - th)]
    return max(x * x + y * y / 2 + (D - th - x - y) ** 2 / 3 for x, y in V)


def check_seed(iv):
    T = {k: (q(v[0]), q(v[1])) for k, v in iv['table'].items()}
    S = iv['seed']
    k = 16
    need(S['moment_order'] == 8 and S['r'] * 8 == k, "seed shape (masses at order 8, k = 16)")
    # (a) filters, caps v_X, masses m_X >= X_8
    v = [filter_ok(T, s, S['filters'][s]) for s in range(3)]
    m = [q(x) for x in S['masses']]
    for s in range(3):
        need(m[s] >= sector_bounds(T, s, 8)[1], f"mass {s} below the X_8 bound")
    # (b)
    h = [vv ** 8 for vv in v]
    C = lambda s, n: capped(m[s], h[s], Fr(n, 8))
    mm = C(0, k) + 2 * C(1, k) + 3 * C(2, k)
    pp = C(0, k) + 2 * C(1, k)
    qs = C(0, 4 * k) + 2 * C(1, 4 * k) + 3 * C(2, 4 * k)
    l, j = S['rho']
    rho = Fr(l, j)
    need(rho >= 1, "rho >= 1")
    D, E, tau, tau0 = (q(S[x]) for x in ('D', 'E', 'tau', 'tau0'))
    need(D ** j > mm ** l, "D > m^rho")
    need(E ** j > pp ** l, "E > p^rho")
    need(tau >= (D + 11 * E) / 12 and tau0 >= (D + 3 * E) / 4, "tau, tau0 lower bounds")
    need(tau <= tau0 < D, "tau <= tau0 < D")
    # (d)
    th = [q(S['theta1'])] + [q(x) for x in S['steps']]
    need(th[0] > 0 and D * th[0] ** 3 <= 1, "theta_1 <= D^(-1/3)")
    need(D <= 2 * th[0] and D * th[0] ** 3 < 1, "2 D^(-1/3) > D")      # D <= 2 th1 < 2 D^(-1/3)
    for i in range(len(th) - 1):
        Ri = R_of(D, tau, tau0, th[i])
        need(th[i] <= th[i + 1], "theta nondecreasing")
        need(Ri < 1 and th[i + 1] ** 4 <= 1 - Ri ** 2, f"theta step {i}")
    need(th[-1] <= tau, "theta_M <= tau")
    need(R_of(D, tau, tau0, th[-1]) < 1, "R(theta_M) < 1")
    # conclusions: 1 - S(2k, b) <= eps_s, 1 - T(4k, b) <= eps_t
    RM = R_of(D, tau, tau0, th[-1])
    es, et, Rq = q(S['eps_s']), q(S['eps_t']), q(S['Rq'])
    need((1 - es) * (1 + RM / th[-1] ** 2) ** 2 <= 1, "eps_s")   # 1 - eps_s <= (1 + R/theta^2)^(-2) <= S
    need(qs >= 1 and (qs - 1) ** l <= Rq ** j, "Rq >= (q*-1)^rho")
    need((1 - et) * (1 + Rq) ** 2 <= 1, "eps_t")                 # 1 - eps_t <= (1 + Rq)^(-2) <= T
    need(0 <= es < 1 and 0 <= et < 1, "defects in [0,1)")
    return es, et, rho


# ---------------------------------------------------------------- 4./5. chain theorem and gap
def declit(s):
    m, _, e = s.partition('e-')
    return Fr(int(m), 10 ** int(e or 0))


def check_chain(iv, es, et, rho):
    c = iv['chain']
    s = [declit(x) for x in c['s']]; t = [declit(x) for x in c['t']]
    r, eps = declit(c['r']), declit(c['eps'])
    J = len(s) - 1
    need(len(t) == J + 1 and J == c['J'], "chain length")
    z = lambda a, b: 1 - (1 - b) * (1 - a) ** 2
    f = lambda u: u * u / (2 * (1 - u) ** 2)
    need(es <= s[0] and et <= t[0], "item 1")
    need(r >= 1, "r >= 1")
    for jj in range(J):
        zj = z(s[jj], t[jj]); need(zj < 1 and f(zj) <= s[jj + 1], f"item 2 (s) at {jj}")
        z2 = z(t[jj], s[jj + 1]); need(z2 < 1 and f(z2) <= t[jj + 1], f"item 2 (t) at {jj}")
        need(r ** (2 ** jj) * zj < 1 - zj, f"item 3 at {jj}")
    need(s[J] <= eps and t[J] <= eps and eps <= Fr(1, 100), "item 4 (eps)")
    need(r ** (2 ** J) * 5 * eps <= 1, "item 4 (rate)")
    beta = rho * q(iv['b'])
    g = q(iv['claimed_gap'])
    need(bool(arbq(r).log() / arbq(beta) > arbq(g)), "claimed gap not below log(r)/beta")
    return g


# ---------------------------------------------------------------- driver
def main(path):
    cert = json.load(open(path))
    ok = True
    res = {'J': [], 'eps': []}
    for iv in cert['intervals']:
        name = f"{iv['mode']:>3} [{float(q(iv['x0'])):.4f}, {float(q(iv['x1'])):.4f}]"
        try:
            check_table(iv); check_trial(iv)
            es, et, rho = check_seed(iv)
            g = check_chain(iv, es, et, rho)
            res[iv['mode']].append((q(iv['x0']), q(iv['x1']), g))
            print(f"{name}: OK, gap > {float(g):.5f}")
        except Fail as e:
            ok = False
            print(f"{name}: FAIL ({e})")
    for mode, lo, hi in (('J', Fr(1), Fr(3)), ('eps', Fr(0), Fr(1, 3))):
        iv = sorted(res[mode])
        cov = bool(iv) and iv[0][0] == lo and iv[-1][1] == hi and all(a[1] == b[0] for a, b in zip(iv, iv[1:]))
        print(f"coverage {mode} [{lo}, {hi}]: {'OK' if cov else 'FAIL'} ({len(iv)} intervals)")
        ok &= cov
    if ok:
        gJ = min(g for _, _, g in res['J']); gE = min(g for _, _, g in res['eps'])
        gJe = min(g / x1 for _, x1, g in res['J'])
        print(f"ALL CHECKS PASS. J in [1,3]: gap > {float(gJ):.6f}; J >= 3: gap > {float(gE):.6f} J "
              f"(>= {float(3 * gE):.4f}); hence gap > {float(min(gJ, 3 * gE)):.6f} for all J >= 1. "
              f"Normalized gamma_* = min({float(gE):.6f}, {float(gJe):.6f}, 1) = {float(min(gE, gJe, 1)):.6f}")
    else:
        print("SOME CHECKS FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
