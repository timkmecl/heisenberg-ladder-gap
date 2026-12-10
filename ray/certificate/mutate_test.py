"""Mutation test of check_ray.py: each targeted corruption of the certificate must be caught."""
import json, copy, io, contextlib, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_ray
from fractions import Fraction as F
C = json.load(open(sys.argv[1]))
def run(cert):
    p = '/tmp/mut.json'; json.dump(cert, open(p, 'w'))
    with contextlib.redirect_stdout(io.StringIO()) as buf:
        rc = check_ray.main(p)
    return rc, [l for l in buf.getvalue().splitlines() if 'FAIL' in l][:1]
rs = lambda x: f"{x.numerator}/{x.denominator}"
def m(desc, fn, i=0):
    c = copy.deepcopy(C); fn(c['intervals'][i]); rc, msg = run(c)
    print(f"{'caught' if rc else 'MISSED'}: {desc}  {msg}")
m("table 8_3 upper end lowered 1e-4", lambda iv: iv['table'].__setitem__('8_3', [iv['table']['8_3'][0], rs(F(iv['table']['8_3'][1]) * (1 - F(1, 10**4)))]))
m("table 4_1 lower end raised 1e-3", lambda iv: iv['table'].__setitem__('4_1', [rs(F(iv['table']['4_1'][0]) * (1 + F(1, 10**3))), iv['table']['4_1'][1]]))
m("grid enclosure at right neighbour raised (lowering is consistent: inputs are trusted)", lambda iv: iv["grid_logZ"][iv["x_right"]].__setitem__("8_2", [str(float(x) + 0.05) for x in iv['grid_logZ'][iv['x_right']]['8_2']]))
m("shift a0 raised 1e-4 (trial)", lambda iv: iv['shift'].__setitem__('a0', rs(F(iv['shift']['a0']) + F(1, 10**4))))
m("filter cap O lowered 1%", lambda iv: iv['seed']['filters'][1].__setitem__('v', rs(F(iv['seed']['filters'][1]['v']) * F(99, 100))))
m("mass N lowered 1%", lambda iv: iv['seed']['masses'].__setitem__(2, rs(F(iv['seed']['masses'][2]) * F(99, 100))))
m("D lowered 1%", lambda iv: iv['seed'].__setitem__('D', rs(F(iv['seed']['D']) * F(99, 100))))
m("eps_s lowered 10%", lambda iv: iv['seed'].__setitem__('eps_s', rs(F(iv['seed']['eps_s']) * F(9, 10))))
m("chain s_3 lowered 10%", lambda iv: iv['chain']['s'].__setitem__(3, str(int(iv['chain']['s'][3].split('e-')[0]) * 9 // 10) + 'e-' + iv['chain']['s'][3].split('e-')[1]))
m("chain r raised 1%", lambda iv: iv['chain'].__setitem__('r', str(int(iv['chain']['r'].split('e-')[0]) * 101 // 100) + 'e-' + iv['chain']['r'].split('e-')[1]))
m("claimed gap raised 1%", lambda iv: iv.__setitem__('claimed_gap', rs(F(iv['claimed_gap']) * F(101, 100))))
m("interval removed (coverage)", lambda iv: None) if False else None
c = copy.deepcopy(C); del c['intervals'][5]; rc, msg = run(c); print(f"{'caught' if rc else 'MISSED'}: interval removed (coverage)  {msg}")
m("eps-mode trial: J-mode roles", lambda iv: iv.__setitem__('mode', 'J'), i=-1)
