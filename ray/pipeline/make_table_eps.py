"""LaTeX table of the ε-form intervals (ε = 1/J⊥; gaps of H^ε = H_rung + ε H_leg, i.e. in units of J⊥).
   python3 -I make_table_eps.py out.tex result_A.json result_B.json ..."""
import json, sys, math
from fractions import Fraction as F
q = lambda s: F(s.replace('//', '/'))
def up5(x):    # defect bounds: round up to 5 decimals
    return f"{math.ceil(F(str(x).replace('//', '/')) * 10**5) / 10**5:.5f}"
def down4(x):  # gap bounds: round down to 4 decimals
    return f"{math.floor(F(x) * 10**4) / 10**4:.4f}"

rows = []
for path in sys.argv[2:]:
    for r in json.load(open(path)):
        assert r.get('mode') == 'eps', path
        if r['gap'] is None:
            raise SystemExit(f"{path}: interval [{r['Ji']}, {r['Jj']}] failed")
        m, _, k = r['chain']['r'].partition('e-')
        rows.append((q(r['Ji']), q(r['Jj']), q(r['b']), r['lift'], r['eps_s'], r['eps_t'],
                     float(F(int(m), 10 ** int(k or 0))), q(r['gap'])))
rows.sort()
for a, b in zip(rows, rows[1:]):
    assert a[1] == b[0], f"hole between {a[:2]} and {b[:2]}"
def lab(x):
    return '0' if x == 0 else (str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}")
def jlab(e):
    return '\\infty' if e == 0 else f"{float(1/e):.4g}"
lines = [f"{{[{lab(r[0])},{lab(r[1])}]}} & {{[{jlab(r[1])},{jlab(r[0])}]}} & {lab(r[2])} & {up5(r[4])} & {up5(r[5])} & {r[6]:.8g} & {down4(r[7])}\\\\"
         for r in rows]
gmin = min(r[-1] for r in rows)
tex = r"""
\paragraph{Strong rung coupling.} For $J_\perp\ge3$ we use the family $H^\varepsilon$, $\varepsilon=1/J_\perp\in[0,\tfrac13]$,
with Remark~\ref{rem:eps-scaling}: traces of $H^\varepsilon_n(g)=H^{\rm rung}_n+\varepsilon H^{\rm leg}_n(g)$ are computed directly
(leg coupling $\varepsilon$, rung coupling $1$; the moment check reads $\Tr(H^\varepsilon_n)^2=(1+2\varepsilon^2)\,3n\,4^n/16$), on the
grids $\varepsilon\in\{\tfrac{8}{45},\dots,\tfrac{16}{45}\}$ with $b_\varepsilon=11$ and $\varepsilon\in\{-\tfrac1{50},0,\dots,\tfrac{11}{50}\}$ with
$b_\varepsilon=7$ (the points outside $[0,\tfrac13]$ only enter as secant neighbours; Lemma~\ref{lem:logconvex} holds on all of
$\R$). The trial state of each interval is optimized at $J=1/\varepsilon_{\rm mid}$, and its energy per rung for $H^\varepsilon$ is
$e_{\rm rung}+\varepsilon e_{\rm leg}$. Gaps below are those of $H^\varepsilon$, i.e.\ $\gamma_L(H(J_\perp))/J_\perp$:
{\small
\[
\begin{array}{ccccccc}
\varepsilon & J_\perp & b_\varepsilon & 1-S(32,\beta)\le & 1-T(64,\beta)\le & r & \gamma_L(H^\varepsilon)>\\\hline
""" + "\n".join(lines) + r"""
\end{array}
\]}
Hence for every $\varepsilon\in(0,\tfrac13]$ and every even $L\ge32$, $H^\varepsilon_L$ has a unique ground state and
$\gamma_L(H^\varepsilon)>%s$, that is, $\gamma_L(H(J_\perp))>%s\,J_\perp$ for every $J_\perp\ge3$.
""" % (f"{float(gmin) - 0.00005:.4f}", f"{float(gmin) - 0.00005:.4f}")
open(sys.argv[1], 'w').write(tex)
print(f"{len(rows)} ε-intervals on [{float(rows[0][0])}, {float(rows[-1][1])}], uniform gap(H^ε) > {float(gmin):.6f}")
