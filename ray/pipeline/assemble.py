"""Assemble the single ray certificate from the bridge results and the stored trace enclosures.
   python3 -I assemble.py ../certificate/ray_certificate_v1.json grid_1_12_result.json grid_12_3_result.json grid_eps_A_result.json grid_eps_B_result.json

Every number is stored as an exact string: rationals "p/q" (or "p"), trace enclosure endpoints as the
decimal repr of the IEEE double that IntervalArithmetic returned (exact dyadic rationals)."""
import json, os, sys, hashlib
from fractions import Fraction as F

D = os.path.dirname(os.path.abspath(__file__))
q = lambda s: F(str(s).replace('//', '/'))
rs = lambda x: str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"
TW = (('1', 1), ('P', 2), ('C', 3))

def tag(x):
    return ('m' if x < 0 else '') + f"{abs(x.numerator)}_{x.denominator}"

def trace_file(mode, x, b):
    if mode == 'eps':
        return os.path.join(D, 'out', f"traces_E{tag(x)}_b{tag(b)}.json")
    return os.path.join(D, 'out', f"traces_J{tag(x)}_b{tag(b)}.json")

def enclosures(mode, x, b):
    t = json.load(open(trace_file(mode, x, b)))
    return {f"{n}_{gi}": t[f"{n}_{g}"]['logZ'] for n in (4, 6, 8) for g, gi in TW}

out = {
    "format": "heisenberg-ladder ray certificate v1",
    "model": ("J form: H(J) = H_leg + J H_rung (leg coupling 1). eps form: H^eps = H_rung + eps H_leg. "
              "Twists g = 1, P = R_z(pi), C = R_z(2pi/3) on the seam leg bonds; table keys 'n_g' with g = 1, 2, 3."),
    "inputs": ("logZ = enclosure of log Tr exp(-b H_n(g)) at each grid point (verified spectra); trial = upper "
               "bounds of <H_leg>/64 and <H_rung>/64 of one MPS per interval (Arb). Everything else is checked."),
    "seed": {"k": 16, "n0": 32, "trial_length": 64, "chain_J": 14, "chain_digits": 8},
    "intervals": [],
}
for path in sys.argv[2:]:
    for r in json.load(open(os.path.join(D, path))):
        mode, b = r.get('mode', 'J'), q(r['b'])
        Ji, Jj = q(r['Ji']), q(r['Jj'])
        Jm, Jp = (q(x) for x in r['neighbours'])
        grid = {rs(x): enclosures(mode, x, b) for x in (Jm, Ji, Jj, Jp)}
        seed = r['seed']
        out["intervals"].append({
            "mode": mode, "b": rs(b), "x0": rs(Ji), "x1": rs(Jj), "x_left": rs(Jm), "x_right": rs(Jp),
            "grid_logZ": grid,
            "trial": {"e_leg_hi": rs(q(r['trial']['e_leg_hi'])), "e_rung_hi": rs(q(r['trial']['e_rung_hi'])),
                      "source": r['trial']['file']},
            "shift": {"a0": rs(q(r['a0'])), "a1": rs(q(r['a1']))},
            "table": {k: [rs(q(v[0])), rs(q(v[1]))] for k, v in r['table'].items()},
            "seed": {"filters": [{"a": f["a"], "qcoeffs": [rs(q(c)) for c in f["q"]], "v": rs(q(f["v"]))} for f in seed["filters"]],
                     "masses": [rs(q(m)) for m in seed["masses"]], "moment_order": seed["q"], "r": seed["r"],
                     "rho": [seed["l"], seed["j"]],
                     **{k: rs(q(seed[k])) for k in ("D", "E", "tau", "tau0", "theta1", "Rq", "eps_s", "eps_t")},
                     "steps": [rs(q(x)) for x in seed["steps"]]},
            "chain": r['chain'],
            "claimed_gap": rs(q(r['gap'])),
        })
out["intervals"].sort(key=lambda iv: (iv["mode"] == "eps", q(iv["x0"])))
s = json.dumps(out, indent=1)
open(sys.argv[1], 'w').write(s)
print(f"{len(out['intervals'])} intervals, {len(s)/1e6:.2f} MB, sha256 {hashlib.sha256(s.encode()).hexdigest()[:16]}")
