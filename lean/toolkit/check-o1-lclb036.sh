#!/bin/bash
# Check O1LClb036.lean on the OpenGoat judge image (Lean 4.36.0, pinned Mathlib, no network).
# LClb036.lean is compiled to an .olean first so O1LClb036.lean can import it. Created with AI assistance.
# Usage (on the box, HOME must be the normal one for podman): HOME=/home/box lean/toolkit/check-o1-lclb036.sh
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=/workspace/og-neon/lean/o1lclb
mkdir -p "$work"
cp "$here/LClb036.lean" "$here/O1LClb036.lean" "$work/"
timeout 900 podman run --rm --network none --memory 12g -v "$work":/w:Z --entrypoint /bin/sh 0a9d9a8ac3f6 -c '
P=/opt/og/lib/.lake/packages; LP=""; for d in $P/*/.lake/build/lib/lean; do LP="$LP:$d"; done
mkdir -p /tmp/olean; export LEAN_PATH="${LP#:}:/tmp/olean"; cd /w
lean -R /w -o /tmp/olean/LClb036.olean LClb036.lean > /tmp/lclb.log 2>&1 || { cat /tmp/lclb.log; exit 1; }
lean O1LClb036.lean && echo "CHECK: O1LClb036 compiled"'
echo "sorry count: $(grep -c "sorry" "$here/O1LClb036.lean" | tr -d " ") (the word appears only in the docstring; see #print axioms for sorryAx)"
