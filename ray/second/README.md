# Second implementation of the ray inputs

The ray certificate (`../certificate/ray_certificate.json`) has two kinds of trusted numerical inputs, both produced by
the Julia pipeline (`../pipeline/traces.jl`, `traces_eps.jl`, `trial_cert.jl`, on top of CertifiedGaps):

* 531 **grid enclosures** `lo ≤ log Tr e^{-b H_n(g; x)} ≤ hi` (n = 4, 6, 8 rungs, twists 1, P, C, at the grid
  couplings; J form `H_leg + x H_rung`, ε form `H_rung + x H_leg`);
* 49 **trial bounds** `⟨H_leg⟩/64 ≤ e_leg_hi`, `⟨H_rung⟩/64 ≤ e_rung_hi` (one χ = 32 MPS per interval).

This directory recomputes both in Python with Arb ball arithmetic (python-flint), sharing no code with the
Julia pipeline, and checks that every new ball lies inside the certificate's bound. It extends the J⊥ = 1
second implementation (`python/arb_enclose.py`, `python/trial_energy.py`).

| File | Content |
|---|---|
| `spectra.py` | eigenvalue enclosures of the twisted ladder with leg coupling K and rung coupling J (S^z and momentum blocks; float eigh, then Weyl + Ostrowski in ball arithmetic, with the residual bound described in `enclose`) |
| `trials.py` | Arb values of ⟨H_leg⟩/L and ⟨H_rung⟩/L for an MPS read from the raw `.f64` tensor files the certificate used |
| `run_all.py` | driver: `plan`, `run` (parallel, resumable), `compare` |

## Running it

Requirements: Python 3.10 or newer, `numpy`, `python-flint` (tested with 0.9.0):
`pip install numpy python-flint`.

```sh
cd ray/second
sh run_laptop.sh                           # = plan, then run in the background (log: run.log)
sh run_laptop.sh compare                   # afterwards; also writes compare.txt (publish that file)

# or by hand:
python3 -I run_all.py plan                 # what is to do / done
python3 -I run_all.py run [--jobs 6]       # everything; resumable. Default jobs = min(cores, RAM / 3.2 GB)
python3 -I run_all.py compare              # must end with "ALL CONTAINED (complete)"
```

Results go to `results/` (`spec_*.npz`, about 1 MB each at n = 8; `trial_*.json`).

**Cost.** 174 spectra for each of n = 4, 6, 8, plus 49 trials. Measured on the 2-core container:
* n = 4 and n = 6 together: 4 min with 2 processes;
* one n = 8 spectrum: about 25–30 min on one core, peak memory about 2.8 GB per process;
* one trial: about 3 min.

So the full run is about 75–85 core-hours, nearly all of it the n = 8 spectra. On an 8-core laptop with
32 GB, use `--jobs 6` or `--jobs 7` (memory: about 2.8 GB per process). Expect roughly 12–15 hours. The run
can be stopped and restarted at any time. A spectrum resumes from its finished blocks (`results/blocks/`).

**Result of the full run (10 Dec 2026).** The run used 6 jobs on a Windows laptop and took about 17.5 hours of computing
(about 105 core-hours). A batch of six 8-rung spectra took about 36 minutes (about 10 spectra per hour), and the last
38 trials about 20 minutes. `compare` printed
`ALL CONTAINED (complete)`: 531 enclosures checked, none not contained, none missing, smallest slack 3.24·10⁻¹² on the
log scale; 49 trial bounds checked, all below the certificate's bounds. The output is in `compare.txt`. The
`results/` folder (about 200 MB) is not published.

`--max-n 6` restricts both `run` and `compare` to n ≤ 6. `--trials-only` and `--spectra-only` split the
work.

## What `compare` checks

* **Grid enclosures.** For every grid enclosure it forms an Arb ball for log Σ exp(−bλ) from the
  eigenvalue enclosures and requires the ball to lie inside the certificate's `[lo, hi]`.
* **Trial bounds.** For every interval it requires the exact upper ends of the trial balls to be strictly
  below `e_leg_hi` and `e_rung_hi`.

Together these confirm each trusted input independently. The true value lies in the new ball, which lies
inside the certificate's interval.

## Status (09 Dec 2026, this container)

* n = 4, 6: all 354 grid enclosures are contained. The smallest margin is 3·10⁻¹² (on the log scale).
* n = 8: one spectrum (twist C, J = 27/25) computed as a test and contained.
* Trials: 11 of 49 computed. They agree with the Julia/Nemo values to about 32 digits, and are below the
  certificate's bounds.
* The full n = 8 run and the remaining trials are left for a machine with more cores.
