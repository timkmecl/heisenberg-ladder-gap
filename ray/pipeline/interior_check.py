"""Independent consistency check: certified 8-rung traces at couplings strictly inside an interval
must lie inside that interval's table (shift a(J) of the interval).  python3 -I interior_check.py result.json…"""
import json, math, os, sys
from fractions import Fraction as F
q = lambda s: F(s.replace('//', '/'))
D = os.path.dirname(os.path.abspath(__file__))
n_ok = n = 0
for path in sys.argv[1:]:
    for r in json.load(open(path)):
        Ji, Jj = q(r['Ji']), q(r['Jj'])
        for fn in os.listdir(os.path.join(D, 'out')):
            if not (fn.startswith('traces_J') and fn.endswith('_b11_1.json')): continue
            p, qq = fn[len('traces_J'):-len('_b11_1.json')].split('_')
            J = F(int(p), int(qq))
            if not (Ji < J < Jj): continue
            t = json.load(open(os.path.join(D, 'out', fn)))
            a = q(r['a0']) + q(r['a1']) * J
            for nn in (4, 6, 8):
                for g, gi in (('1', 1), ('P', 2), ('C', 3)):
                    if f'{nn}_{g}' not in t: continue
                    lo, hi = [float(x) for x in t[f'{nn}_{g}']['logZ']]
                    z0, z1 = math.exp(lo - 11 * nn * float(a)), math.exp(hi - 11 * nn * float(a))
                    blo, bhi = [float(q(x)) for x in r['table'][f'{nn}_{gi}']]
                    ok = blo <= z0 and z1 <= bhi
                    n += 1; n_ok += ok
                    if not ok: print('OUTSIDE', float(J), nn, g, (z0, z1), (blo, bhi))
print(f'{n_ok}/{n} interior trace checks inside their tables')
