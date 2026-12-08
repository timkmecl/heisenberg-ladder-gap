#!/bin/sh
# Adds the compiled trial check to a CertifiedGaps checkout that already has patches 0001-0002 and followup 0003 applied.
# Usage: sh setup.sh /path/to/CertifiedGaps
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
CG=$(cd "$1" && pwd)
cp "$HERE/LadderCompiled.lean" "$HERE/LadderCompiledRun.lean" "$CG/code/lean/"
cat >> "$CG/lakefile.toml" <<TOML

[[require]]
name = "ladder_eval"
path = "$HERE/eval"

[[lean_lib]]
name = "LadderCompiled"
srcDir = "code/lean"
roots = ["LadderCompiled", "LadderCompiledRun"]
TOML
cd "$CG" && lake update ladder_eval
echo "Now run, inside $CG:  lake build LadderCompiledRun"
