#!/bin/sh
# Adds the ray formalization (library LadderRay) to a CertifiedGaps checkout at 52ddcdc with
# certifiedgaps/patches/0001-0002 applied (the isotropic-ladder model files HeisenbergLadder*).
# Usage: sh setup.sh /path/to/CertifiedGaps ; then, inside it: lake build LadderRay.Final
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
CG=$(cd "$1" && pwd)
mkdir -p "$CG/code/lean/LadderRay"
cp "$HERE"/LadderRay/*.lean "$CG/code/lean/LadderRay/"
cat >> "$CG/lakefile.toml" <<TOML

[[lean_lib]]
name = "LadderRay"
srcDir = "code/lean"
globs = ["LadderRay.+"]
TOML
echo "Now run, inside $CG:  lake build LadderRay.Final"
