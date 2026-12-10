#!/bin/sh
# Adds Stage 3 (the library LadderStage3 and the precompiled package packed_eval) to a
# CertifiedGaps checkout at 52ddcdc with patches/0001-0002 and followup/0003 applied.
# Usage: sh setup.sh /path/to/CertifiedGaps ; then, inside it: lake build LadderStage3.Final
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
CG=$(cd "$1" && pwd)
mkdir -p "$CG/code/lean/LadderStage3"
cp "$HERE"/LadderStage3/*.lean "$CG/code/lean/LadderStage3/"
cat >> "$CG/lakefile.toml" <<TOML

[[require]]
name = "packed_eval"
path = "$HERE/packedeval"

[[lean_lib]]
name = "LadderStage3"
srcDir = "code/lean"
globs = ["LadderStage3.+"]
TOML
cd "$CG" && lake update packed_eval
echo "Now run, inside $CG:  lake build LadderStage3.Final   (kernel-only part)"
echo "and, for the compiled totals:  lake build LadderStage3.Totals"
