#!/bin/sh
# Full second-implementation run of the ray inputs (about 75-85 core-hours; resumable).
#   sh run_laptop.sh            # starts in the background, log in run.log; check with: tail run.log
#   sh run_laptop.sh compare    # after it finishes (or any time, for a partial check)
cd "$(dirname "$0")"
python3 -c "import numpy, flint" || { echo "install first: pip install numpy python-flint"; exit 1; }
if [ "$1" = "compare" ]; then python3 -I run_all.py compare | tee compare.txt; exit 0; fi
python3 -I run_all.py plan
nohup python3 -I run_all.py run "$@" > run.log 2>&1 &
echo "started (pid $!); progress: tail -f $(pwd)/run.log ; afterwards: sh run_laptop.sh compare"
