"""Widen every interval-table entry of the ray certificate outward by a relative 10^-12 (lower ends down,
upper ends up, then rounded outward to 15 decimals), so that the table check no longer depends on margins of
about 10^-18. The sector masses m_X, which must dominate the order-8 sector bound computed from the table,
are raised to that bound (rounded up to 15 decimals) where needed; everything else (filters, seed constants,
chains, grid enclosures, trial bounds) is unchanged. Afterwards check_ray.py and the Lean checks must pass.
    python3 -I widen_tables.py in.json out.json"""
import json, sys, math
from fractions import Fraction as Fr

REL = Fr(1, 10 ** 12); DEN = 10 ** 15
q = lambda s: Fr(str(s).replace('//', '/'))


def fmt(x):
    return f"{x.numerator}/{x.denominator}"


cert = json.load(open(sys.argv[1]))
for iv in cert["intervals"]:
    for k, (lo, hi) in iv["table"].items():
        lo, hi = q(lo), q(hi)
        assert 0 < lo < hi
        lo2 = Fr(math.floor(lo * (1 - REL) * DEN), DEN)
        hi2 = Fr(math.ceil(hi * (1 + REL) * DEN), DEN)
        iv["table"][k] = [fmt(lo2), fmt(hi2)]
# order-8 sector bounds (Lemma "sector moments"), as in check_ray.py
INV = [(Fr(1, 12), Fr(3, 12), Fr(8, 12)), (Fr(1, 12), Fr(3, 12), Fr(-4, 12)), (Fr(1, 4), Fr(-1, 4), Fr(0))]
raised = 0
for iv in cert["intervals"]:
    T = {k: (q(v[0]), q(v[1])) for k, v in iv["table"].items()}
    for s_ in range(3):
        hi = sum(w * (T[f"8_{g}"][1] if w > 0 else T[f"8_{g}"][0]) for g, w in zip((1, 2, 3), INV[s_]))
        m = q(iv["seed"]["masses"][s_])
        if m < hi:
            iv["seed"]["masses"][s_] = fmt(Fr(math.ceil(hi * DEN), DEN)); raised += 1
print("masses raised:", raised)
cert["format"] = cert["format"].replace("v1", "v2")
cert["inputs"] += " v2: interval tables widened outward by a relative 1e-12 (widen_tables.py)."
json.dump(cert, open(sys.argv[2], "w"), indent=1)
print("written", sys.argv[2])
