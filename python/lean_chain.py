"""Generate a CertifiedGaps ChainCertificate (Lu's Lean format) from seed defects, in exact rationals.
Mirrors code/lean/CertifiedGaps/ChainCheck.lean `ChainCertificate.Valid`:
  0<r, 0<eps<=1/100, s_J<=eps, t_J<=eps, r^(2^J)*(5 eps)<=1, s_j,t_j<=1,
  z(s_j,t_j)<1, f(z(s_j,t_j))<=s_{j+1}, z(t_j,s_{j+1})<1, f(z(t_j,s_{j+1}))<=t_{j+1},
  r^(2^j) z(s_j,t_j) < 1 - z(s_j,t_j),
with z(a,b) = 1-(1-b)(1-a)^2, f(z) = z^2/(2(1-z)^2).  Numbers are rounded to 8 significant digits
(up for defects, down for r) and written as Lean scientific literals  m e-k."""
from fractions import Fraction as F
import math, sys, json
sys.set_int_max_str_digits(0)


def z(a, b): return 1 - (1 - b) * (1 - a) ** 2
def f(x): return x * x / (2 * (1 - x) ** 2)


def sig8(x, up=True):
    """Round positive rational x to 8 significant digits (up or down); return (Fraction, lean_literal)."""
    e = len(str(x.numerator)) - len(str(x.denominator))
    while F(10) ** e > x: e -= 1
    while F(10) ** (e + 1) <= x: e += 1
    e -= 7
    scale = F(10) ** (-e)
    m = x * scale
    mi = math.ceil(m) if up else math.floor(m)
    while mi >= 10 ** 8: mi = math.ceil(F(mi, 10)) if up else mi // 10; e += 1
    val = F(mi) * F(10) ** e
    lit = f"{mi}e{e}" if e < 0 else f"{mi * 10 ** e}"
    return val, lit


def chain(s0, t0, J=14):
    s = [sig8(F(s0))]; t = [sig8(F(t0))]
    for j in range(J):
        sj, tj = s[-1][0], t[-1][0]
        zs = z(sj, tj); assert zs < 1
        s.append(sig8(f(zs)))
        zt = z(tj, s[-1][0]); assert zt < 1
        t.append(sig8(f(zt)))
    eps = sig8(max(s[-1][0], t[-1][0]))
    # rate: r^(2^j) z_j < 1 - z_j for j < J  and  r^(2^J) * 5 eps <= 1
    bound = min([((1 - z(s[j][0], t[j][0])) / z(s[j][0], t[j][0])) for j in range(J)] and [None] or [None])
    rcands = []
    for j in range(J):
        zj = z(s[j][0], t[j][0])
        q = (1 - zj) / zj
        lq = math.log(q.numerator) - math.log(q.denominator)
        rcands.append(math.exp(lq / 2 ** j))
    # last: r^(2^J) <= 1/(5 eps); compute in logs (eps may underflow float)
    le = math.log(eps[0].numerator) - math.log(eps[0].denominator)
    rcands.append(math.exp(-(math.log(5) + le) / 2 ** J))
    r = sig8(F(min(rcands)) * F(999999, 1000000), up=False)
    return s, t, r, eps


def valid(s, t, r, eps, J):
    S = [x[0] for x in s]; T = [x[0] for x in t]; R = r[0]; E = eps[0]
    ok = 0 < R and 0 < E <= F(1, 100) and S[J] <= E and T[J] <= E and R ** (2 ** J) * (5 * E) <= 1
    ok &= all(S[j] <= 1 and T[j] <= 1 for j in range(J + 1))
    for j in range(J):
        zs = z(S[j], T[j]); zt = z(T[j], S[j + 1])
        ok &= zs < 1 and f(zs) <= S[j + 1] and zt < 1 and f(zt) <= T[j + 1] and R ** (2 ** j) * zs < 1 - zs
    return ok


if __name__ == "__main__":
    jf, name = sys.argv[1], sys.argv[2]
    d = json.load(open(jf))
    beta = F(d["b0"]) * F(d["rho"])
    s0 = F(1) - F(d["S_lower"]) + F(1, 10 ** 12); t0 = F(1) - F(d["T_lower"]) + F(1, 10 ** 12)
    J = 14
    s, t, r, eps = chain(s0, t0, J)
    assert valid(s, t, r, eps, J), "certificate invalid"
    gap = math.log(float(r[0])) / float(beta)
    print(f"{name}: n0={d['n0']} beta={beta} s0={float(s[0][0]):.6g} t0={float(t[0][0]):.6g}  r={float(r[0]):.6f}  "
          f"Lu-chain gap log r/beta = {gap:.6f}   (Valid checked in exact rationals)")
    lean = f'''/-- `ladder-Jperp-1` (isotropic): seed `(n0, beta0) = ({d['n0']}, {beta})` from the moment-and-trial
initialization (seed_exact.py); `log r / beta0 >= {gap:.9f}`. -/
def {name} : ChainCertificate where
  s := [{", ".join(x[1] for x in s)}]
  t := [{", ".join(x[1] for x in t)}]
  r := {r[1]}
  ε := {eps[1]}

theorem {name}_valid : {name}.Valid := by decide +kernel
'''
    open(f"lean_{name}.lean", "w").write(lean)
    json.dump(dict(name=name, n0=d["n0"], beta=str(beta), s=[x[1] for x in s], t=[x[1] for x in t], r=r[1], eps=eps[1],
                   gap=gap), open(f"lean_{name}.json", "w"), indent=1)
