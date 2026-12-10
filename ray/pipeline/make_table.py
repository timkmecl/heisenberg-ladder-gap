"""Build the certificate subsection of ray_section.tex from bridge result files.
   python3 -I make_table.py out.tex grid_1_12_result.json grid_12_3_result.json ..."""
import json, sys, math
from fractions import Fraction as F

def q(s):
    return F(s.replace('//', '/'))

def up5(x):    # defect bounds: round up to 5 decimals
    return f"{math.ceil(F(str(x).replace('//', '/')) * 10**5) / 10**5:.5f}"
def down4(x):  # gap bounds: round down to 4 decimals
    return f"{math.floor(F(x) * 10**4) / 10**4:.4f}"

rows, gaps = [], []
for path in sys.argv[2:]:
    for r in json.load(open(path)):
        if r['gap'] is None:
            raise SystemExit(f"{path}: interval [{r['Ji']}, {r['Jj']}] failed")
        Ji, Jj, g = q(r['Ji']), q(r['Jj']), q(r['gap'])
        m, _, k = r['chain']['r'].partition('e-')
        rr = F(int(m), 10 ** int(k or 0))
        rows.append((Ji, Jj, r['lift'], r['eps_s'], r['eps_t'], f'{float(rr):.8g}', g))
rows.sort()
for a, b in zip(rows, rows[1:]):
    assert a[1] == b[0], f"gap in coverage between {a} and {b}"
lo, hi = rows[0][0], rows[-1][1]
gmin = min(r[-1] for r in rows)

def fmt(x):
    return f"{float(x):.4g}"

lines = [f"{{[{fmt(r[0])},{fmt(r[1])}]}} & {up5(r[3])} & {up5(r[4])} & {r[5]} & {down4(r[6])}\\\\"
         for r in rows]
tex = r"""
\subsection{Certificate on \texorpdfstring{$[%s,%s]$}{[%s, %s]}}\label{sec:ray-cert}
""" % (fmt(lo), fmt(hi), fmt(lo), fmt(hi)) + r"""Grid couplings $J_i$ as listed (each interval's neighbours serve for the secants of
Lemma~\ref{lem:secant}), $b_0=11$, $k=16$; the traces $\varphi_{n,g}(J_i)$ are enclosed as in
Proposition~\ref{prop:spectra}, with the moment check generalized to $\Tr H_n(g;J)^2=(2+J^2)\,3n\,4^n/16$. For each
interval a separate $\chi=32$ trial state is obtained by iTEBD at its midpoint; its leg and rung energies on $64$ rungs are
enclosed in 128-bit ball arithmetic, and $a(J)=-(e_{\rm leg}+Je_{\rm rung})-1.5\cdot10^{-5}$ (coefficients rounded to
rationals). Corollary~\ref{cor:interval-table} gives the nine table entries, the filters are re-optimized per interval, and
every hypothesis of Proposition~\ref{prop:interval-seed} is checked in exact rational arithmetic, including those of
Theorem~\ref{thm:chain} (with $J=14$ and eight-digit rounding, as in Section~\ref{sec:proof}). The rate $r$ and the
bound $\log(r)/\beta$, $\beta=\rho b_0$, are:
{\small
\[
\begin{array}{ccccc}
\text{interval} & 1-S(32,\beta)\le & 1-T(64,\beta)\le & r & \gamma_L>\\\hline
""" + "\n".join(lines) + r"""
\end{array}
\]}
Hence for every $J_\perp\in[%s,%s]$ and every even $L\ge32$ the ground state of $H_L(J_\perp)$ is unique and
$\gamma_L>%s$. (As a consistency check, independently computed traces at interior couplings lie inside the
corresponding tables.)
""" % (fmt(lo), fmt(hi), f"{float(gmin) - 0.00005:.4f}")
open(sys.argv[1], 'w').write(tex)
print(f"{len(rows)} intervals on [{float(lo)}, {float(hi)}], uniform gap > {float(gmin):.6f}")
