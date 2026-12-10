#!/bin/sh
# ε form: for each midpoint ε (rational p/q), iTEBD at J = 1/ε, then certified split energies (the same
# e_leg, e_rung; the bridge combines them as e_rung + ε e_leg). Output out/trialcert_E<p>_<q>.json.
CGJ=/home/claude/ext/CertifiedGaps/code/julia
D=$(dirname "$0")
for E in "$@"; do
  T=$(echo "$E" | tr '/' '_')
  [ -s "$D/out/trialcert_E$T.json" ] && continue
  [ -e "$D/out/claim_E$T" ] && continue; touch "$D/out/claim_E$T"
  J=$(python3 -I -c "from fractions import Fraction as F; print(float(1/F('$E')))")
  OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 -I "$D/trial.py" "$J" 32 "$D/out/mps_E$T.npz" > "$D/out/itebd_E$T.json"
  python3 -I -c "
import numpy as np, sys
d = np.load(sys.argv[1])
for k in 'AB':
    np.ascontiguousarray(d[k], dtype='<f8').tofile(sys.argv[2] + '_' + k + '.f64')
" "$D/out/mps_E$T.npz" "$D/out/mps_E$T"
  OPENBLAS_NUM_THREADS=1 julia --project=$CGJ "$D/trial_cert.jl" "$D/out/mps_E${T}_A.f64" "$D/out/mps_E${T}_B.f64" > "$D/out/trialcert_E$T.json"
  echo "ε=$E (J=$J): $(cat "$D/out/itebd_E$T.json")"
done
