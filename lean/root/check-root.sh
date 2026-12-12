#!/bin/bash
# lean/root/check-root.sh: compile StevenHrovatRoot.lean with the box's Lean (lean-toolchain: Lean 4.36.0, prelude only,
# no Mathlib, no network) and write its D-008 check log StevenHrovatRoot.lean.check from that run.
# The log is written only if the compile exits 0, prints no warning or error, and every #print axioms line names no
# axiom other than StevenHrovat.root, propext, Quot.sound, Classical.choice (no sorryAx). Created with AI assistance.
# Usage: HOME=/home/box lean/root/check-root.sh
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); f=StevenHrovatRoot.lean
export PATH=$HOME/.elan/bin:$PATH
cd "$here"
ver=$(cd .. && lean --version)
log=$(mktemp)
if ! lean "$f" > "$log" 2>&1; then cat "$log"; echo "CHECK: FAIL (compile)"; exit 1; fi
cat "$log"
if grep -qiE "warning|error|sorry" "$log"; then echo "CHECK: FAIL (warning, error or sorry in the log)"; exit 1; fi
bad=$(grep -oE "axioms: \[[^]]*\]" "$log" | tr -d '[]' | sed 's/axioms: //' | tr ',' '\n' | sed 's/^ *//' | grep -vxE "StevenHrovat\.root|propext|Quot\.sound|Classical\.choice" || true)
if [ -n "$bad" ]; then echo "CHECK: FAIL (unexpected axiom: $bad)"; exit 1; fi
norm=$(python3 -c "import hashlib,re,sys;print(hashlib.sha256(re.sub(rb'\s+',b' ',open(sys.argv[1],'rb').read())).hexdigest())" "$f")
raw=$(sha256sum "$f" | cut -d' ' -f1)
{
  echo "CHECK: PASS"
  echo "file: $f"
  echo "sha256: $norm"
  echo "bytes-sha256: $raw"
  echo "checked: $(date '+%Y-%m-%d %H:%M %Z') by lean/root/check-root.sh on the box ($ver)"
  echo "evidence: first-hand compile, exit 0, no warning, no sorry; #print axioms output follows"
  sed 's/^/  /' "$log"
  echo "note: 'sha256' is the harness/odp D-008 binding (sha256 of the whitespace-normalized bytes); 'bytes-sha256' is sha256 of the raw file bytes. harness/odp only reads this log; it never runs Lean."
} > "$f.check"
rm -f "$log"
echo "wrote $here/$f.check"
