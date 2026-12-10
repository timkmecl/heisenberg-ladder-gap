"""Second implementation of the ray inputs: driver.

    python3 -I run_all.py plan                         list the work (spectra, trials) and what is done
    python3 -I run_all.py run [--jobs P] [--max-n N] [--trials-only|--spectra-only]
                                                       compute (resumable: finished results are skipped)
    python3 -I run_all.py compare [--max-n N]          check the certificate against the results

Inputs: ../certificate/ray_certificate.json (grid couplings, inverse temperatures, enclosures; trial bounds)
and the MPS tensors ../pipeline/out/mps_*_{A,B}.f64. Results go to ./results/ (spectra: spec_*.npz, trials: trial_*.json).

`compare` recomputes, for every grid enclosure (mode, x, b, n, g) of the certificate, an Arb ball for
log Tr e^{-b H} from the eigenvalue enclosures, and requires it to lie inside the certificate's [lo, hi];
for every interval it requires the trial balls to lie below the certificate's e_leg_hi and e_rung_hi.
Both are needed for an independent confirmation: the true value is in this ball, hence in the certificate."""
import json, os, sys, time, argparse
from fractions import Fraction
from multiprocessing import Pool
import numpy as np, flint
from flint import arb
flint.ctx.prec = 128

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import spectra, trials

CERT = os.path.join(HERE, "..", "certificate", "ray_certificate.json")
OUT = os.path.join(HERE, "..", "pipeline", "out")
RES = os.path.join(HERE, "results")
GNAME = {"1": "1", "2": "P", "3": "C"}


def q(s):
    return Fraction(str(s).replace("//", "/"))


def couplings(mode, x):
    return (Fraction(1), x) if mode == "J" else (x, Fraction(1))   # (K legs, J rungs)


def load():
    cert = json.load(open(CERT))
    grid = {}
    for iv in cert["intervals"]:
        for xs, d in iv["grid_logZ"].items():
            for k, (lo, hi) in d.items():
                n, g = k.split("_")
                key = (iv["mode"], q(xs), q(iv["b"]), int(n), GNAME[g])
                grid[key] = (float(lo), float(hi))
    trials_ = []
    for i, iv in enumerate(cert["intervals"]):
        src = iv["trial"]["source"]                   # out/trialcert_<tag>.json
        tag = os.path.basename(src)[len("trialcert_"):-len(".json")]
        trials_.append((i, tag, q(iv["trial"]["e_leg_hi"]), q(iv["trial"]["e_rung_hi"])))
    return grid, trials_


def spec_tasks(grid, max_n):
    t = sorted({(n, g, *couplings(mode, x)) for (mode, x, b, n, g) in grid if n <= max_n},
               key=lambda z: (-z[0], z[1], z[2], z[3]))
    return t


def spec_file(n, g, K, J):
    return os.path.join(RES, f"spec_n{n}_{g}_K{spectra.tag(K)}_J{spectra.tag(J)}.npz")


def trial_file(tag):
    return os.path.join(RES, f"trial_{tag}.json")


def do_spec(task):
    n, g, K, J = task
    t0 = time.time()
    spectra.spectrum(n, g, K, J, RES)
    return f"spectrum n={n} {g} K={K} J={J}: {time.time()-t0:.0f}s"


def do_trial(tag):
    f = trial_file(tag)
    if os.path.exists(f):
        return f"trial {tag}: done before"
    t0 = time.time()
    A = trials.read(os.path.join(OUT, f"mps_{tag}_A.f64"), 32)
    B = trials.read(os.path.join(OUT, f"mps_{tag}_B.f64"), 32)
    T = np.einsum('asb,btc,dse,etf->adcf', A, B, A, B).reshape(32 ** 2, -1)
    sc = 2.0 ** (-np.round(np.log2(max(abs(np.linalg.eigvals(T)))) / 4))
    el, er = trials.parts(A * sc, B * sc, 64)
    json.dump(dict(tag=tag, e_leg=str(el), e_rung=str(er),
                   e_leg_upper=list(map(int, el.upper().man_exp())),
                   e_rung_upper=list(map(int, er.upper().man_exp()))), open(f + ".tmp", "w"))
    os.replace(f + ".tmp", f)
    return f"trial {tag}: {time.time()-t0:.0f}s"


def run_task(t):
    try:
        return do_trial(t[1]) if t[0] == "trial" else do_spec(t[1])
    except Exception as e:  # report and continue
        return f"FAILED {t}: {e!r}"


def plan(args):
    grid, tr = load()
    st = spec_tasks(grid, args.max_n)
    tags = sorted({t[1] for t in tr})
    for n in (4, 6, 8):
        tot = [s for s in st if s[0] == n]
        done = [s for s in tot if os.path.exists(spec_file(*s))]
        print(f"spectra n={n}: {len(done)}/{len(tot)} done")
    print(f"trials: {sum(os.path.exists(trial_file(t)) for t in tags)}/{len(tags)} done")
    print(f"grid enclosures: {len(grid)}; intervals: {len(tr)}")
    print("estimated single-core time: n=8 spectrum ≈ 25 min, n=6 ≈ 3 s, trial ≈ 3 min")


def run(args):
    os.makedirs(RES, exist_ok=True)
    grid, tr = load()
    tasks = []
    if not args.trials_only:
        tasks += [("spec", s) for s in spec_tasks(grid, args.max_n) if not os.path.exists(spec_file(*s))]
    if not args.spectra_only:
        tasks += [("trial", t) for t in sorted({t[1] for t in tr}) if not os.path.exists(trial_file(t))]
    print(f"{len(tasks)} tasks on {args.jobs} processes", flush=True)
    with Pool(args.jobs, maxtasksperchild=1) as pool:
        for msg in pool.imap_unordered(run_task, tasks):
            print(time.strftime("%H:%M:%S"), msg, flush=True)


def logZ_ball(lo, hi, b):
    """Arb ball containing log Σ exp(-b λ_i) for λ_i ∈ [lo_i, hi_i] (b > 0)."""
    bb = arb(b.numerator) / b.denominator
    m = float(lo.min())
    s = arb(0)
    for l, h in zip(lo, hi):
        lam = arb(float(l)).union(arb(float(h)))
        s += (-(bb * (lam - arb(m)))).exp()
    return -bb * arb(m) + s.log()


def compare(args):
    grid, tr = load()
    bad = 0; worst = (0, None); cnt = 0; missing = 0; cache = {}
    for (mode, x, b, n, g), (lo, hi) in sorted(grid.items(), key=lambda z: (z[0][0], z[0][1], z[0][3], z[0][4])):
        if n > args.max_n:
            continue
        f = spec_file(n, g, *couplings(mode, x))
        if not os.path.exists(f):
            missing += 1; continue
        if f not in cache:
            with np.load(f) as d:
                cache = {f: (d["lo"], d["hi"])}
        L = logZ_ball(*cache[f], b)
        ok = arb(lo) <= L.lower() and L.upper() <= arb(hi)
        cnt += 1
        slack = min(float(L.lower()) - lo, hi - float(L.upper()))
        if not ok:
            bad += 1
            print(f"NOT CONTAINED: {mode} x={x} b={b} n={n} g={g}: cert [{lo!r}, {hi!r}], second {L}")
        if worst[1] is None or slack < worst[0]:
            worst = (slack, (mode, str(x), str(b), n, g))
    print(f"grid enclosures: {cnt} checked, {bad} not contained, {missing} missing (spectra not computed); "
          f"smallest slack {worst[0]:.2e} at {worst[1]}")
    tbad = 0; tcnt = 0; tmiss = 0
    for i, tag, el_hi, er_hi in tr:
        f = trial_file(tag)
        if not os.path.exists(f):
            tmiss += 1; continue
        d = json.load(open(f))
        def exact(me):  # man·2^exp as a Fraction
            m_, e_ = me
            return Fraction(m_) * (Fraction(2) ** e_)
        el, er = exact(d["e_leg_upper"]), exact(d["e_rung_upper"])
        ok = el < el_hi and er < er_hi
        tcnt += 1
        if not ok:
            tbad += 1
            print(f"TRIAL NOT BELOW: interval {i} ({tag}): e_leg {float(el)} vs {float(el_hi)}, "
                  f"e_rung {float(er)} vs {float(er_hi)}")
    print(f"trials: {tcnt} checked, {tbad} not below the certificate's bounds, {tmiss} missing")
    full = (missing == 0 and tmiss == 0 and args.max_n == 8)
    verdict = "ALL CONTAINED" if bad == 0 and tbad == 0 else "FAILURES"
    print(f"{verdict}{' (complete)' if full else ' (partial)'}")
    return 0 if bad == 0 and tbad == 0 else 1


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("cmd", choices=["plan", "run", "compare"])
    try:   # default: as many processes as cores and memory allow (an n = 8 spectrum peaks near 2.8 GB)
        mem = os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES")
        jobs = max(1, min(os.cpu_count() or 1, int(mem / 3.2e9)))
    except (ValueError, OSError, AttributeError):
        jobs = 1
    p.add_argument("--jobs", type=int, default=jobs)
    p.add_argument("--max-n", type=int, default=8)
    p.add_argument("--trials-only", action="store_true")
    p.add_argument("--spectra-only", action="store_true")
    a = p.parse_args()
    sys.exit({"plan": plan, "run": run, "compare": compare}[a.cmd](a) or 0)
