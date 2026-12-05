"""Independent check of the trace table used by the Lean theorem.

Recomputes the nine shifted traces e^{-b0 a n} Tr e^{-b0 H_n(R)} (n = 4, 6, 8; R = 1, P, C) from the
eigenvalue enclosures of this implementation (data/arb_enclosures, produced by arb_enclose.py) in
Arb ball arithmetic, and checks that each lies strictly inside the corresponding table interval of
the CertifiedGaps certificate (data/certificate_J1.json, "inputs" -> "table").

    python3 check_table.py
"""
import json, os
from fractions import Fraction as Fr
import numpy as np
from flint import arb, ctx

ctx.prec = 200
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "data")
a, b0 = Fr(115607, 100000), 11
cert = json.load(open(os.path.join(DATA, "certificate_J1.json")))

def q(s):
    n, d = s.split("//"); return Fr(int(n), int(d))

def ball(x):
    return arb(x.numerator) / x.denominator

ok = True
for n in (4, 6, 8):
    for g in "1PC":
        c = np.load(os.path.join(DATA, "arb_enclosures", f"cert_arb_n{n}_{g}.npz"))
        def total(vals):
            u, cnt = np.unique(vals, return_counts=True)
            s = arb(0)
            for v, m in zip(u, cnt):
                s += int(m) * (-(arb(b0) * (arb(float(v)) + ball(a) * n))).exp()
            return s
        low, high = total(c["hi"]), total(c["lo"])      # exp is decreasing
        tlo, thi = map(q, cert["inputs"]["table"][f"{n}_{g}"])
        inside = bool(low > ball(tlo)) and bool(high < ball(thi))
        ok &= inside
        print(f"n={n} R={g}: [{low.lower().str(14)}, {high.upper().str(14)}]  table [{float(tlo)}, {float(thi)}]  inside: {inside}")
print("ALL INSIDE:", ok)
raise SystemExit(0 if ok else 1)
