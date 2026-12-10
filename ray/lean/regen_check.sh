#!/bin/sh
# Regenerates Data.lean, Grid.lean, ChecksJ.lean, ChecksEps.lean from the certificate and compares them
# with the committed copies. Usage: sh regen_check.sh ../certificate/ray_certificate.json
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
T=$(mktemp -d)
python3 -I "$HERE/gen_data.py" "$1" "$T"
python3 -I "$HERE/gen_checks.py" "$1" "$T"
for f in Data Grid ChecksJ ChecksEps; do cmp "$T/$f.lean" "$HERE/LadderRay/$f.lean" && echo "$f.lean: identical"; done
rm -rf "$T"
