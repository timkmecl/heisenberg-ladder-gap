#!/bin/sh
# For each midpoint J: iTEBD χ=32 MPS (float, not part of the proof) → raw f64 tensors → certified
# split energies (Arb) in out/trialcert_J<J>.json.   Usage: sh run_trials.sh 1.01 1.03 ...
CGJ=/home/claude/ext/CertifiedGaps/code/julia
D=$(dirname "$0")
for J in "$@"; do
  [ -s "$D/out/trialcert_J$J.json" ] && continue
  [ -e "$D/out/claim_J$J" ] && continue; touch "$D/out/claim_J$J"
  OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 -I "$D/trial.py" "$J" 32 "$D/out/mps_J$J.npz" > "$D/out/itebd_J$J.json"
  python3 -I -c "
import numpy as np, sys
d = np.load(sys.argv[1])
for k in 'AB':
    np.ascontiguousarray(d[k], dtype='<f8').tofile(sys.argv[2] + '_' + k + '.f64')
" "$D/out/mps_J$J.npz" "$D/out/mps_J$J"
  OPENBLAS_NUM_THREADS=1 julia --project=$CGJ "$D/trial_cert.jl" "$D/out/mps_J${J}_A.f64" "$D/out/mps_J${J}_B.f64" > "$D/out/trialcert_J$J.json"
  echo "J=$J: $(cat "$D/out/itebd_J$J.json")"
done
