#!/bin/bash
# harness/dryrun.sh [--real]: exercise every subcommand in a scratch dir. Touches no og task, no real lock,
# no real session folder, never runs og. With --real it also makes one tiny real call to each worker.
set -u
HERE=$(cd "$(dirname "$0")" && pwd); C=$HERE/council
T=$(mktemp -d); export COUNCIL_SESSIONS=$T/sessions COUNCIL_LOCK_DIR=$T/locks; mkdir -p $T/locks
CR=${COUNCIL_ROOT:-/workspace/council}   # the council repo (LESSONS.md, packs, sessions, STATE.md)
REAL=${COUNCIL_REAL_SESSIONS:-$CR/opengoat/sessions}
echo "scratch dir: $T (sessions and locks live only there)"
ok(){ if [ "$1" = "$2" ]; then echo "PASS $3"; else echo "FAIL $3 (got $1, wanted $2)"; FAILS=$((FAILS+1)); fi; }
FAILS=0
echo; echo "## 1. session new + brief (hashed parts)"
S=$($C session new hunt); echo "session: $S"; echo "Find one piece that fits an ETM. Answer in two lines." > $T/task.md
$C brief hunt $T/task.md --session $S
echo; echo "## 1b. per-front worker rules are in the brief, after the packs and before the task"
python3 - $HERE <<'PY' > $T/rules-check.txt
import json, sys, os
here = sys.argv[1]; fr = json.load(open(os.path.join(here, "fronts.json")))
for f in ("pnp", "rd", "hunt"):
    rules = fr[f].get("rules", [])
    print("rules-listed", f, len(rules))
    for r in rules:
        print("rules-present", f, os.path.exists(os.path.join(here, r["path"])))
PY
cat $T/rules-check.txt
echo; echo "## 1c. the meta front (design rounds with no og lock and no packs): session + brief with LESSONS, task, frame-first only"
S2=$($C session new meta); echo "session: $S2"; $C brief meta $T/task.md --session $S2 > $T/brief-meta.txt; ok $? 0 "meta brief builds"
ok "$(grep -c '^front meta, 3 parts' $T/brief-meta.txt)" 1 "meta brief has exactly 3 parts (LESSONS, TASK, FRAME-FIRST)"
for f in pnp rd hunt; do
  $C brief $f $T/task.md --out $T/b-$f.md > $T/brief-$f.txt
  n_rules=$(grep -cE "^=== PART [0-9]+/[0-9]+: (WORKER RULES|DMP BLOCK SOURCES)" $T/b-$f.md)
  order=$(grep -oE "^=== PART [0-9]+/[0-9]+: [^|]*" $T/b-$f.md | sed -E 's/^=== PART [0-9]+\/[0-9]+: //' | cut -c1-14 | tr '\n' '>')
  echo "$f order: $order"
  ok "$n_rules" 1 "$f brief has its rules part"
done
# rd stays 5 parts; pnp/hunt gain toolkit pointers+README (7 parts)
grep -q "^=== PART 4/5: TASK" $T/b-rd.md && echo "PASS rd task is part 4 of 5" || { echo "FAIL rd task position"; FAILS=$((FAILS+1)); }
grep -q "^=== PART 4/7: TASK" $T/b-pnp.md && echo "PASS pnp task is part 4 of 7" || { echo "FAIL pnp task position"; FAILS=$((FAILS+1)); }
grep -q "^=== PART 4/7: TASK" $T/b-hunt.md && echo "PASS hunt task is part 4 of 7" || { echo "FAIL hunt task position"; FAILS=$((FAILS+1)); }
grep -q "LEAN TOOLKIT POINTERS" $T/b-pnp.md && echo "PASS pnp has toolkit pointers" || { echo "FAIL pnp toolkit"; FAILS=$((FAILS+1)); }
grep -q "LEAN TOOLKIT POINTERS" $T/b-hunt.md && echo "PASS hunt has toolkit pointers" || { echo "FAIL hunt toolkit"; FAILS=$((FAILS+1)); }
grep -q "LEAN TOOLKIT POINTERS" $T/b-rd.md && { echo "FAIL rd must not get Lean toolkit"; FAILS=$((FAILS+1)); } || echo "PASS rd has no Lean toolkit"
grep -q "^=== REQUIRED: WRITE THE DMP FRAME FIRST" $T/b-pnp.md && echo "PASS frame-first still present" || { echo "FAIL frame-first missing"; FAILS=$((FAILS+1)); }
# 1d. Lean toolkit parts resolve on disk
ok "$(grep -c '^front hunt, 7 parts' $T/brief-hunt.txt)" 1 "hunt brief reports 7 parts"
ok "$(test -f $HERE/lean-toolkit-pointers.md && echo 1 || echo 0)" 1 "lean-toolkit-pointers.md exists"
echo "council root: ${COUNCIL_ROOT:-/workspace/council} ; harness dir: $HERE"
# 1e. worker-rule quotes of Steven's turns recorded in docs/DECISIONS.md stay byte for byte (run-0312: rules/hunt.md
#     still quoted the superseded 2026-12-11 vAPI note after D-011 t1688u). A source line naming "(tNNNNu)" and
#     docs/DECISIONS.md is followed by "> " lines; each must be a "> " line of DECISIONS.md. Scratch copy: a changed quote fails.
cat > $T/quotecheck.py <<'PY2'
import re, sys
rules, dec = sys.argv[1:-1], open(sys.argv[-1], encoding="utf-8").read().split("\n")
decq = {l[2:] for l in dec if l.startswith("> ")}
n = bad = 0
for r in rules:
    lines = open(r, encoding="utf-8").read().split("\n")
    for i, l in enumerate(lines):
        if re.search(r"\(t\d+u\)", l) and "docs/DECISIONS.md" in l:
            j = i + 1
            while j < len(lines) and lines[j].startswith("> "):
                n += 1; bad += lines[j][2:] not in decq; j += 1
print(n, bad)
PY2
ok "$(python3 $T/quotecheck.py $HERE/rules/*.md $HERE/../docs/DECISIONS.md | awk '{print ($1>0 && $2==0)}')" 1 "(1e) rules quote DECISIONS.md turns byte for byte"
sed 's/two viable readings at this point/two viable readings/' $HERE/rules/hunt.md > $T/hunt-changed.md
ok "$(python3 $T/quotecheck.py $T/hunt-changed.md $HERE/../docs/DECISIONS.md | awk '{print ($2>0)}')" 1 "(1e) a changed quote is caught"

echo; echo "## 2. ask --dry-run (exact commands, nothing executed)"
$C ask neon $S/briefs/hunt-task.md --dry-run; $C ask opus $S/briefs/hunt-task.md --dry-run
echo; echo "## 3. ask with a fake worker: exit code, timeout, secret scrubbing"
CLAUDE_CODE_OAUTH_TOKEN=dryrun-fake-secret-value-123 COUNCIL_FAKE_WORKER='echo "hello $CLAUDE_CODE_OAUTH_TOKEN ghp_abcdefghijklmnopqrstuvwxyz0123456"; exit 3' $C ask opus $S/briefs/hunt-task.md --session $S; ok $? 1 "ask returns 1 on worker failure"
COUNCIL_FAKE_WORKER='timeout "$COUNCIL_TIMEOUT" sleep 5' $C ask neon $S/briefs/hunt-task.md --session $S --timeout 1; ok $? 1 "timeout recorded"
grep -q "dryrun-fake-secret\|ghp_abc" -r $S && { echo "FAIL secret leaked into session folder"; FAILS=$((FAILS+1)); } || echo "PASS no secret in any session file"
$C step --note "stamped" $S "og submit (fake, stands in for a hand-in)" -- true; ok $? 0 "step passes exit code"
echo; echo "## 4. step log written by the harness"; cat $S/steps.md
echo; echo "## 5. lock registry on COPIES of the real lock files (real ones are not touched)"
cp -p /workspace/og-neon/session-*.lock $T/locks/ 2>/dev/null
# Seed a young pnp lock so the BUSY check does not depend on Front A being live
printf '%s\n' "routine run dryrun-seed front A" > $T/locks/session-pnp.lock
$C lock all status
# 5-fixture (run-0400, hunt/2026-12-13-0401): the copies above are shown for status only. A copy of a LIVE desk lock
# carries "owner <session>" (owner checks, 2026-12-12), so the unowned free/take/claim below were refused (exit 5/3)
# and the section reported 2 failures that said nothing about the code (run-0312 snag). Drop the copied rd/hunt/meta
# locks in the scratch dir only (the real files are never touched); the seeded pnp lock stays.
fixture_locks() { for f in "$1"/session-*.lock; do [ -e "$f" ] || continue; [ "$(basename "$f")" = session-pnp.lock ] || rm -f "$f"; done; }
FX=$T/locks-fixture; mkdir -p $FX; printf '%s\n' "routine run live-elsewhere front C" "owner hunt/live-elsewhere" > $FX/session-hunt.lock
printf '%s\n' "routine run dryrun-seed front A" > $FX/session-pnp.lock
fixture_locks $FX; ok "$(ls $FX | tr '\n' ' ')" "session-pnp.lock " "(5-fixture) fixture drops an owned live-lock copy, keeps the seeded pnp lock"
fixture_locks $T/locks
$C lock pnp take >/dev/null; ok $? 3 "take refused while a young lock exists"
$C lock rd free; $C lock rd take 40d1ef2a988b; $C lock hunt free; $C lock hunt take
$C lock hunt claim 96571b6ccbf7; ok $? 0 "claim a task"
$C lock rd claim 96571b6ccbf7 >/dev/null; ok $? 4 "same task claimed by another front: COLLISION"
touch -d '4 hours ago' $T/locks/session-pnp.lock; $C lock pnp take; ok $? 0 "stale lock (>3h) is taken over"
echo; echo "## 5b. lock owner check (Lessons 53 and 55; a newer run's lock is never freed by an older run)"
LK=$T/locks-owner; mkdir -p $LK; CL="env COUNCIL_LOCK_DIR=$LK $C"; LF=$LK/session-rd.lock
$CL lock rd take --session rd/2026-12-12-0210 >/dev/null; ok $? 0 "(o1) take with --session records an owner"
grep -qx "owner rd/2026-12-12-0210" $LF && echo "PASS (o1) owner line written" || { echo "FAIL (o1) no owner line"; FAILS=$((FAILS+1)); }
$CL lock rd status | grep -q "owner: rd/2026-12-12-0210" && echo "PASS (o1) status shows the owner" || { echo "FAIL (o1) status owner"; FAILS=$((FAILS+1)); }
$CL lock rd free --session rd/2026-12-12-0234 > $T/o2.txt; ok $? 5 "(o2) free by a different session is refused (exit 5)"
grep -q "REFUSED free rd: lock is owned by session rd/2026-12-12-0210, not rd/2026-12-12-0234" $T/o2.txt && echo "PASS (o2) refusal names owner and caller" || { echo "FAIL (o2) refusal text"; cat $T/o2.txt; FAILS=$((FAILS+1)); }
[ -f $LF ] && echo "PASS (o2) lock still there" || { echo "FAIL (o2) lock removed"; FAILS=$((FAILS+1)); }
$CL lock rd free > $T/o3.txt; ok $? 5 "(o3) free with no session id on an owned lock is refused"
grep -q "pass --session" $T/o3.txt && echo "PASS (o3) refusal says how to identify yourself" || { echo "FAIL (o3) text"; FAILS=$((FAILS+1)); }
$CL lock rd claim 40d1ef2a988b --session rd/2026-12-12-0234 >/dev/null; ok $? 5 "(o3b) claim by a different session is refused"
$CL lock rd takeover --session rd/2026-12-12-0234 > $T/o4.txt; ok $? 0 "(o4) takeover by the newer run works"
grep -q "previous owner rd/2026-12-12-0210" $T/o4.txt && grep -q "| routine run" $T/o4.txt && echo "PASS (o4) old owner and old lock text printed for the log" || { echo "FAIL (o4) takeover output"; cat $T/o4.txt; FAILS=$((FAILS+1)); }
grep -qx "owner rd/2026-12-12-0234" $LF && grep -qx "takeover-of rd/2026-12-12-0210" $LF && echo "PASS (o4) new owner recorded, takeover noted" || { echo "FAIL (o4) lock content"; cat $LF; FAILS=$((FAILS+1)); }
$CL lock rd free --session rd/2026-12-12-0210 >/dev/null; ok $? 5 "(o5) the OLD run closing later cannot free the newer run's lock"
[ -f $LF ] && echo "PASS (o5) newer lock survives" || { echo "FAIL (o5) newer lock freed"; FAILS=$((FAILS+1)); }
$CL lock rd free --session 2026-12-12-0234 >/dev/null; ok $? 0 "(o6) the owner frees it (session id without the front prefix matches)"
printf 'routine run legacy front B\ntask 40d1ef2a988b\n' > $LF
$CL lock rd free >/dev/null; ok $? 0 "(o7) legacy lock without an owner line: free works as before"
$CL lock rd take >/dev/null; ok $? 0 "(o7) take without --session still works (no owner recorded)"
grep -q "^owner" $LF && { echo "FAIL (o7) owner invented"; FAILS=$((FAILS+1)); } || echo "PASS (o7) no owner line invented"
$CL lock rd free >/dev/null
$CL lock rd take --session rd/A >/dev/null; touch -d '4 hours ago' $LF
$CL lock rd take --session rd/B >/dev/null; ok $? 0 "(o8) stale (>3h) lock is taken over with a new owner"
grep -qx "owner rd/B" $LF && echo "PASS (o8) stale takeover records the new owner" || { echo "FAIL (o8) owner"; FAILS=$((FAILS+1)); }
COUNCIL_SESSION=rd/A $CL lock rd free >/dev/null; ok $? 5 "(o9) COUNCIL_SESSION env identifies the caller (wrong one refused)"
$CL lock rd free --session rd/A --force > $T/o10.txt; ok $? 0 "(o10) --force frees another run's lock and says so"
grep -q "^forced: freeing a lock owned by rd/B" $T/o10.txt && echo "PASS (o10) forced free is announced" || { echo "FAIL (o10) text"; FAILS=$((FAILS+1)); }
$CL lock rd takeover >/dev/null 2>&1; ok $? 2 "(o11) takeover without a session id is refused"
echo; echo "## 5c. lean-sidecar: a sidecar only from a real clean check; nothing on failure (D-008)"
SC=$T/sidecar; mkdir -p $SC
printf 'import Mathlib\ntheorem t1 : 1 + 1 = 2 := by norm_num\ntheorem t2 (p : Prop) : p ∨ ¬p := Classical.em p\n' > $SC/Good.lean
printf 'import Mathlib\ntheorem s1 : 1 = 2 := by sorry\n' > $SC/Sorry.lean
printf 'import Mathlib\ntheorem e1 : 1 = 2 := by norm_num\n' > $SC/Bad.lean
printf 'import Mathlib\naxiom foo : 1 = 2\ntheorem a1 : 1 = 2 := foo\n' > $SC/Axiom.lean
if command -v podman >/dev/null 2>&1 && podman image exists 0a9d9a8ac3f6 2>/dev/null; then
  $HERE/lean-sidecar $SC/Good.lean >/dev/null; ok $? 0 "(s1) clean file: sidecar written"
  grep -qx "CHECK: PASS" $SC/Good.lean.check && grep -q "^sha256: " $SC/Good.lean.check && echo "PASS (s1) log says CHECK: PASS with a sha256" || { echo "FAIL (s1) log content"; FAILS=$((FAILS+1)); }
  ok "$(python3 - <<PY
import importlib.machinery, importlib.util
l = importlib.machinery.SourceFileLoader("odpm", "$HERE/odp"); s = importlib.util.spec_from_loader("odpm", l); m = importlib.util.module_from_spec(s); l.exec_module(m)
print(m.lean_checked(open("$SC/Good.lean","rb").read(), open("$SC/Good.lean.check","rb").read()))
PY
)" True "(s1) odp counts the file with that sidecar"
  echo "-- edited after the check" >> $SC/Good.lean
  ok "$(python3 - <<PY
import importlib.machinery, importlib.util
l = importlib.machinery.SourceFileLoader("odpm", "$HERE/odp"); s = importlib.util.spec_from_loader("odpm", l); m = importlib.util.module_from_spec(s); l.exec_module(m)
print(m.lean_checked(open("$SC/Good.lean","rb").read(), open("$SC/Good.lean.check","rb").read()))
PY
)" False "(s1) an edit voids the sidecar (hash-bound)"
  $HERE/lean-sidecar $SC/Sorry.lean >/dev/null; ok $? 1 "(s2) sorry: refused"
  $HERE/lean-sidecar $SC/Bad.lean >/dev/null; ok $? 1 "(s3) compile error: refused"
  $HERE/lean-sidecar $SC/Axiom.lean >/dev/null; ok $? 1 "(s4) file with its own axiom: refused"
  ls $SC | grep -c "check$" | { read n; ok "$n" 1 "(s5) only the clean file got a sidecar (Sorry, Bad, Axiom wrote nothing)"; }
  # (s6) --module mode (pnp/2026-12-15-1450, Q-decisions-015): a core-Lean file (no import Lean) and one importing it
  SM=$T/sidecar-mod; mkdir -p $SM
  printf 'namespace CoreA\ntheorem ca (n : Nat) : n + 0 = n := rfl\nend CoreA\n' > $SM/CoreA.lean
  printf 'import CoreA\ntheorem cb (n : Nat) : n + 0 = n := CoreA.ca n\n' > $SM/CoreB.lean
  printf 'theorem cs : 1 = 2 := by sorry\n' > $SM/CoreS.lean
  $HERE/lean-sidecar $SM/CoreA.lean --module >/dev/null; ok $? 0 "(s6) core-only file, --module: sidecar written"
  $HERE/lean-sidecar $SM/CoreB.lean --module > $SM/b.txt; ok $? 0 "(s6) file importing a sibling module, --module: sidecar written"
  ok "$(grep -c 'decls=1,' $SM/b.txt)" 1 "(s6) only the file's own declarations are counted (decls=1)"
  $HERE/lean-sidecar $SM/CoreS.lean --module >/dev/null; ok $? 1 "(s6) sorry under --module: refused"
  ok "$(ls $SM | grep -c 'check$')" 2 "(s6) CoreS wrote no sidecar"
else
  echo "SKIP (s1-s5) podman or the judge image is not available here; lean-sidecar needs it (it never writes a sidecar without a real run)"
fi
echo; echo "## 5d. ledger-ids lint on a scratch copy: a duplicate token is caught, a clean tree passes"
LT=$T/ledger; mkdir -p $LT/harness $LT/docs $LT/layers; cp $HERE/ledger-ids $LT/harness/; printf 'x {Q-demo-001}\ny {Q-demo-002}\n' > $LT/layers/a.md
python3 $LT/harness/ledger-ids lint >/dev/null; ok $? 0 "(l1) clean scratch tree: lint exits 0"
printf 'z {Q-demo-001}\n' >> $LT/layers/a.md
python3 $LT/harness/ledger-ids lint >/dev/null; ok $? 1 "(l2) duplicate token: lint exits 1"
ok "$(python3 $LT/harness/ledger-ids next demo)" "Q-demo-003" "(l3) next gives the next free id"
echo "NOTE real tree: $(python3 $HERE/ledger-ids lint | tail -1)"
echo; echo "## 5e. pin-check on a scratch tree: a matching copy passes, a changed copy fails, an Ek over an undeclared pin fails (Q-rootchain-007)"
PT=$T/pin; mkdir -p $PT/harness $PT/e0 $PT/layers/x; cp $HERE/pin-check $PT/harness/; printf 'demo bytes\n' > $PT/copy.bin
printf -- '-- scratch pin\nE0 PIN demo SHA256 %s ;\n' "$(sha256sum $PT/copy.bin | cut -c1-64)" > $PT/e0/pin.pdl
printf 'EK x OVER E0 @demo HASH <not-computed> {\n}\n' > $PT/layers/x/ek.pdl
python3 $PT/harness/pin-check --copy demo=$PT/copy.bin >/dev/null; ok $? 0 "(p1) copy matches its pin, Ek over a declared pin: exit 0"
printf 'changed\n' >> $PT/copy.bin
python3 $PT/harness/pin-check --copy demo=$PT/copy.bin >/dev/null; ok $? 1 "(p2) changed copy: exit 1"
printf 'EK y OVER E0 @other HASH <not-computed> {\n}\n' > $PT/layers/x/ek2.pdl
python3 $PT/harness/pin-check >/dev/null; ok $? 1 "(p3) Ek over an undeclared E0 token: exit 1"
echo "NOTE real tree: $(python3 $HERE/pin-check | tail -1)"
echo; echo "## 5f. chain-check on scratch repos: a held copy that matches its pin passes, a changed copy fails, DMP holding a later rung fails, a diamond is reported not failed (Q-rootchain-007 b)"
CT=$T/chain; mkdir -p $CT/dmp $CT/grav/vendor/dmp $CT/cm/vendor/dmp $CT/cm/vendor/im/vendor/dmp
chash(){ ( cd "$1" && export LC_ALL=C && { find . -type f ! -path ./PIN -print0 | sort -z | while IFS= read -r -d '' f; do printf '%s\n' "${f#./}"; cat "$f"; done; } | sha256sum | cut -c1-64 ); }
cpin(){ printf 'source\thttps://example.invalid/%s\ncommit\t%s\nversion\t%s\nsha256\t%s\n' "$2" "$3" "$4" "$(chash $1)" > $1/PIN; }
printf '1\n' > $CT/dmp/VERSION; printf 'rule\n' > $CT/dmp/00.md
cp $CT/dmp/* $CT/grav/vendor/dmp/; cpin $CT/grav/vendor/dmp dmp aaaa 1
python3 $HERE/chain-check dmp=$CT/dmp gravity=$CT/grav >/dev/null; ok $? 0 "(c1) held copy matches its pin, DMP holds nothing: exit 0"
printf 'changed\n' >> $CT/grav/vendor/dmp/00.md
python3 $HERE/chain-check gravity=$CT/grav >/dev/null; ok $? 1 "(c2) changed held copy: exit 1"
mkdir -p $CT/dmp/vendor/gravity; printf 'x\n' > $CT/dmp/vendor/gravity/f; cpin $CT/dmp/vendor/gravity gravity bbbb 0
python3 $HERE/chain-check dmp=$CT/dmp >/dev/null; ok $? 1 "(c3) DMP holds gravity (points back up the chain): exit 1"
printf '1\n' > $CT/cm/vendor/dmp/VERSION; cpin $CT/cm/vendor/dmp dmp aaaa 1
printf '0\n' > $CT/cm/vendor/im/vendor/dmp/VERSION; cpin $CT/cm/vendor/im/vendor/dmp dmp cccc 0; cpin $CT/cm/vendor/im im dddd 1
python3 $HERE/chain-check cm=$CT/cm > $CT/c4.txt; ok $? 0 "(c4) two pinned dmp commits inside cm: exit 0"
ok "$(grep -c '^DIAMOND cm sees 2 pinned commits of dmp' $CT/c4.txt)" 1 "(c4) the diamond is reported"
ok "$(grep -cE "subprocess.run\(\[\"git\", \"-C\", gd, \"(cat-file|archive)\"|subprocess.run\(\[\"git\", \"-C\", gitdir, \"archive\"" $HERE/chain-check)" 2 "(c5) chain-check's only subprocesses are read-only git cat-file / archive"
ok "$(grep -c "og-neon\|\"og\"" $HERE/chain-check)" 0 "(c6) chain-check never runs og"
echo; echo "## 6. pace from the real logs, onto a COPY of STATE.md (the real STATE.md is not touched)"
cp "$CR/STATE.md" $T/STATE.md
COUNCIL_SESSIONS=$REAL $C pace --state $T/STATE.md
echo; echo "## 7. pace --write twice on the copy is idempotent"
COUNCIL_SESSIONS=$REAL $C pace --state $T/STATE.md --write >/dev/null; COUNCIL_SESSIONS=$REAL $C pace --state $T/STATE.md | tail -1
echo; echo "## 7b. pace counts take/submit/drop when the label carries --hub (run-1709: rd steps 'og --hub rd take' counted 0)"
PS=$T/pacesess/rd/2099-01-02-0000; mkdir -p $PS
printf '| start | end | step | rc | note |\n|---|---|---|---|---|\n| 10:00:00.000 | 10:00:05.000 | og --hub rd take abc | 0 |  |\n| 10:00:06.000 | 10:00:09.000 | og --hub rd submit abc | 0 |  |\n| 10:00:10.000 | 10:00:12.000 | og take def | 2 |  |\n| 10:00:13.000 | 10:00:14.000 | og --hub pnp drop def | 0 |  |\n' > $PS/steps.md
printf '## Pace\n\n| session | window | steps | outcome |\n|---|---|---|---|\n' > $T/STATE-pace.md
COUNCIL_SESSIONS=$T/pacesess $C pace --state $T/STATE-pace.md --write > /dev/null
ok "$(grep -c 'take attempts 2, refused 1; worker calls 0) | submit steps 1, drops 1' $T/STATE-pace.md)" 1 "(7b) pace counts --hub labelled take/submit/drop"
echo; echo "## 9. odp (the MINTED harness): never runs og, refuses to mint while pressing"
ODPT=$T/odp; mkdir -p $ODPT/locks $ODPT/sessions/rd
for i in 01 02 03 04 05 06; do mkdir -p $ODPT/sessions/rd/2099-01-01-00$i; done
COUNCIL_SESSIONS=$ODPT/sessions COUNCIL_LOCK_DIR=$ODPT/locks ODP_MINT_FILE=$ODPT/SETUP-MINTED.json $HERE/odp check > $ODPT/check.txt; ok $? 1 "odp check fails while a tidy trigger holds"
grep -q "^FAIL desk-tidy-trigger-1  rd    6 sessions" $ODPT/check.txt && echo "PASS odp counts session folders" || { echo "FAIL odp session count"; FAILS=$((FAILS+1)); }
COUNCIL_SESSIONS=$ODPT/sessions COUNCIL_LOCK_DIR=$ODPT/locks ODP_MINT_FILE=$ODPT/SETUP-MINTED.json $HERE/odp mint --write > /dev/null; ok $? 3 "odp mint refused while pressing"
ok "$(test -e $ODPT/SETUP-MINTED.json && echo 1 || echo 0)" 0 "no mint file written on refusal"
$HERE/odp og setup > /dev/null; ok $? 3 "odp og prints and exits 3"
ok "$(grep -cE "\[\"og\"|'og'|og-neon/bin/og" $HERE/odp)" 0 "odp source starts no og process"
echo; echo "## 9p. odp pin-check-gate (Q-rootchain-007 c): a broken pin fails odp, the real tree passes"
PG=$T/odppin; mkdir -p $PG/harness $PG/e0 $PG/layers/x; cp $HERE/odp $HERE/pin-check $PG/harness/
printf 'EK x OVER E0 @nosuch HASH <not-computed> {\n}\n' > $PG/layers/x/ek.pdl
ok "$(python3 - "$PG/harness/odp" "$PG" <<'PYG'
import importlib.machinery, importlib.util, sys
l = importlib.machinery.SourceFileLoader("odpm", sys.argv[1]); s = importlib.util.spec_from_loader("odpm", l); m = importlib.util.module_from_spec(s); l.exec_module(m)
m.KBL = sys.argv[2]; print(m.pins_check()[0])
PYG
)" False "(g1) EK over an undeclared E0 token: pin-check-gate fails"
ok "$(python3 - "$HERE/odp" <<'PYG'
import importlib.machinery, importlib.util, sys
l = importlib.machinery.SourceFileLoader("odpm", sys.argv[1]); s = importlib.util.spec_from_loader("odpm", l); m = importlib.util.module_from_spec(s); l.exec_module(m)
print(m.pins_check()[0])
PYG
)" True "(g2) real tree: pin-check-gate passes (Ek HASH <not-computed> is OPEN, not FAIL)"
echo; echo "## 9b. odp self-mint: (a) refuse while pressing, (b) no-op on unchanged manifest, (c) new mint on changed manifest"
# a scratch git copy of the kbl repo root, so the manifest can be changed without touching the real repo
OT=$T/odpgreen; mkdir -p $OT/root/harness $OT/sessions $OT/locks
cp -r $HERE/../docs $HERE/../layers $HERE/../e0 $OT/root/ 2>/dev/null
cp $HERE/odp $HERE/setup.json $HERE/pin-check $OT/root/harness/
(cd $OT/root && git init -q && git add -A && git -c user.name=dryrun -c user.email=dryrun@example.invalid commit -qm seed)
# green state: every desk tidy is recent (0 sessions newer), routine names the desks, locks stale or absent
for d in pnp hunt rd; do
  sed -i -E 's/^- Last desk tidy:.*$/- Last desk tidy: session 2099-12-31-2359/; s/^- Sessions since last desk tidy:.*$/- Sessions since last desk tidy: 0/' $OT/root/layers/$d/DESK.md
done
mkdir -p $OT/council/opengoat; printf 'layers/pnp/DESK.md layers/hunt/DESK.md layers/rd/DESK.md\n' > $OT/council/opengoat/ROUTINE.md
OG="env COUNCIL_ROOT=$OT/council COUNCIL_SESSIONS=$OT/sessions COUNCIL_LOCK_DIR=$OT/locks ODP_MINT_FILE=$OT/root/harness/SETUP-MINTED.json"
MF=$OT/root/harness/SETUP-MINTED.json
# (a) make one desk pressing again, then mint must refuse and write nothing
cp $OT/root/layers/rd/DESK.md $OT/rd-green.md
sed -i -E 's/^- Last desk tidy:.*$/- Last desk tidy: none yet/' $OT/root/layers/rd/DESK.md
for i in 01 02 03 04 05 06; do mkdir -p $OT/sessions/rd/2099-06-01-00$i; done
$OG $OT/root/harness/odp mint --write > $OT/a.txt; ok $? 3 "(a) mint refuses while a check fails"
ok "$(test -e $MF && echo 1 || echo 0)" 0 "(a) no mint file written on refusal"
cp $OT/rd-green.md $OT/root/layers/rd/DESK.md
$OG $OT/root/harness/odp check > $OT/green.txt; ok $? 0 "green fixture: every check passes"
# (c) first mint on a changed (new) manifest writes mint-1
$OG $OT/root/harness/odp mint --write > $OT/c1.txt; ok $? 0 "(c) first mint writes"
M1=$(python3 -c "import json;print(json.load(open('$MF'))['id'])" 2>/dev/null); echo "first mint: $M1"
case "$M1" in mint-1-*) echo "PASS (c) first mint is mint-1-<sha>";; *) echo "FAIL (c) first mint id $M1"; FAILS=$((FAILS+1));; esac
# (b) same manifest again: no-op, same id, file unchanged
cp $MF $OT/m1.json
$OG $OT/root/harness/odp mint --write > $OT/b.txt; ok $? 0 "(b) repeated mint exits 0"
ok "$(grep -c "^no change, still $M1$" $OT/b.txt)" 1 "(b) prints 'no change, still mint-1-<sha>'"
cmp -s $MF $OT/m1.json && echo "PASS (b) mint file unchanged, N not bumped" || { echo "FAIL (b) mint file changed"; FAILS=$((FAILS+1)); }
# (c) change the manifest: next mint is mint-2
echo "dryrun change" >> $OT/root/docs/LEARNINGS.md
$OG $OT/root/harness/odp mint --write > $OT/c2.txt; ok $? 0 "(c) mint after a manifest change writes"
M2=$(python3 -c "import json;print(json.load(open('$MF'))['id'])"); echo "second mint: $M2"
case "$M2" in mint-2-*) echo "PASS (c) changed manifest gives mint-2-<sha>";; *) echo "FAIL (c) second mint id $M2"; FAILS=$((FAILS+1));; esac
ok "$(python3 -c "import json;print(json.load(open('$MF'))['previous'])")" "$M1" "(c) mint-2 records mint-1 as previous"
echo; echo "## 9c. mint manifest ignores volatile desk counters, still sees real content changes"
# (d) only the state-block counters change: no new mint
sed -i -E 's/^- Sessions since last desk tidy:.*$/- Sessions since last desk tidy: 0 (recounted later, same count)/; s/^- Last desk tidy:.*$/- Last desk tidy: session 2099-12-31-2358/' $OT/root/layers/pnp/DESK.md
cp $MF $OT/m2.json
$OG $OT/root/harness/odp mint --write > $OT/d.txt; ok $? 0 "(d) counter-only change: mint exits 0"
ok "$(grep -c "^no change, still $M2$" $OT/d.txt)" 1 "(d) counter-only change prints 'no change, still mint-2-<sha>'"
cmp -s $MF $OT/m2.json && echo "PASS (d) counter-only change wrote nothing" || { echo "FAIL (d) mint file changed"; FAILS=$((FAILS+1)); }
# same for the other two desks, and a bold-label variant
sed -i -E 's/^- Sessions since last desk tidy:.*$/- Sessions since last desk tidy: 0 (recounted)/' $OT/root/layers/hunt/DESK.md $OT/root/layers/rd/DESK.md
$OG $OT/root/harness/odp mint --write > $OT/d2.txt
ok "$(grep -c "^no change, still $M2$" $OT/d2.txt)" 1 "(d) hunt/rd counter changes still no change"
cmp -s $MF $OT/m2.json && echo "PASS (d) still nothing written" || { echo "FAIL (d) mint file changed"; FAILS=$((FAILS+1)); }
# (e) a real content change in a desk file (not a counter) mints N+1
echo "- Open steps named, not assumed: dryrun structural change" >> $OT/root/layers/pnp/DESK.md
$OG $OT/root/harness/odp mint --write > $OT/e.txt; ok $? 0 "(e) real desk content change: mint exits 0"
M3=$(python3 -c "import json;print(json.load(open('$MF'))['id'])"); echo "third mint: $M3"
case "$M3" in mint-3-*) echo "PASS (e) real content change gives mint-3-<sha>";; *) echo "FAIL (e) mint id $M3"; FAILS=$((FAILS+1));; esac
# (e2) a change to the other state-block lines (open threads) is content too and mints
sed -i -E 's/^- Open threads:.*$/- Open threads: dryrun changed/' $OT/root/layers/rd/DESK.md
$OG $OT/root/harness/odp mint --write > $OT/e2.txt
M4=$(python3 -c "import json;print(json.load(open('$MF'))['id'])")
case "$M4" in mint-4-*) echo "PASS (e2) open-threads change gives mint-4-<sha>";; *) echo "FAIL (e2) mint id $M4"; FAILS=$((FAILS+1));; esac
echo; echo "## 9d. desk-lock-quiet follows the routine's stale-lock rule"
# routine (Harness): "A lock is stale if steps.md is unchanged for 15 minutes and no agy or claude for that front is alive (pgrep)."
LD=$T/odplock; mkdir -p $LD/locks $LD/proc $LD/sessions/pnp/2099-12-31-2358
printf 'routine run 2099-12-31T23:58:00+01:00 front A\n' > $LD/locks/session-pnp.lock
echo "| step |" > $LD/sessions/pnp/2099-12-31-2358/steps.md
OL="env COUNCIL_ROOT=$OT/council COUNCIL_SESSIONS=$LD/sessions COUNCIL_LOCK_DIR=$LD/locks ODP_PROC=$LD/proc ODP_MINT_FILE=$OT/root/harness/SETUP-MINTED.json"
cp $MF $OT/m4.json
# (f) lock recent AND active (steps.md just written, no worker): blocks
$OL $OT/root/harness/odp mint --write > $OT/f.txt; ok $? 3 "(f) recent + active lock: mint refuses"
grep -q "^FAIL desk-lock-quiet      pnp   lock LIVE: steps.md changed" $OT/f.txt && echo "PASS (f) pnp lock reported LIVE (steps.md recent)" || { echo "FAIL (f) lock detail"; FAILS=$((FAILS+1)); }
cmp -s $MF $OT/m4.json && echo "PASS (f) nothing written" || { echo "FAIL (f) mint file changed"; FAILS=$((FAILS+1)); }
# (g) steps.md unchanged >= 15 min but a worker (agy) is alive: still LIVE, blocks
touch -d '20 minutes ago' $LD/sessions/pnp/2099-12-31-2358/steps.md
mkdir -p $LD/proc/4242; echo agy > $LD/proc/4242/comm
$OL $OT/root/harness/odp mint --write > $OT/g.txt; ok $? 3 "(g) quiet steps but worker alive: mint refuses"
grep -q "agy/claude process(es) alive" $OT/g.txt && echo "PASS (g) pnp lock reported LIVE (worker alive)" || { echo "FAIL (g) lock detail"; FAILS=$((FAILS+1)); }
rm -rf $LD/proc/4242
# (h) steps.md unchanged >= 15 min and no worker: stale by the routine rule, does not block
$OL $OT/root/harness/odp mint --write > $OT/h.txt; ok $? 0 "(h) stale lock: mint not refused"
grep -q "^PASS desk-lock-quiet      pnp   lock stale by the routine rule" $OT/h.txt && echo "PASS (h) pnp lock reported stale by the routine rule" || { echo "FAIL (h) lock detail"; FAILS=$((FAILS+1)); }
# (i) steps.md missing: cannot judge, counts as LIVE
mv $LD/sessions/pnp/2099-12-31-2358/steps.md $LD/steps.bak
$OL $OT/root/harness/odp check > $OT/i.txt
grep -q "steps.md not readable" $OT/i.txt && echo "PASS (i) unreadable steps.md counts as LIVE" || { echo "FAIL (i) missing steps.md"; FAILS=$((FAILS+1)); }
mv $LD/steps.bak $LD/sessions/pnp/2099-12-31-2358/steps.md
echo; echo "## 9e. artifact-set manifest (D-005): each step kind mints, churn does not"
# fresh green fixture; council fixture is a git repo so committed verdict snapshots are read
AT=$T/odpart; mkdir -p $AT/sessions $AT/locks; cp -r $OT/root $AT/root; rm -f $AT/root/harness/SETUP-MINTED.json
cp -r $OT/council $AT/council; mkdir -p $AT/council/opengoat/sessions/pnp/2099-12-31-2300
(cd $AT/council && git init -q && git add -A && git -c user.name=dryrun -c user.email=dryrun@example.invalid commit -qm seed)
OA="env COUNCIL_ROOT=$AT/council COUNCIL_SESSIONS=$AT/sessions COUNCIL_LOCK_DIR=$AT/locks ODP_MINT_FILE=$AT/root/harness/SETUP-MINTED.json"
AM=$AT/root/harness/SETUP-MINTED.json
kinds() { python3 -c "import json;print(','.join(json.load(open('$AM'))['kinds']))"; }
mintid() { python3 -c "import json;print(json.load(open('$AM'))['id'])"; }
$OA $AT/root/harness/odp mint --write > /dev/null; ok "$(kinds)" "GENESIS" "(k0) first artifact-set mint is GENESIS"
nochange() { cp $AM $AT/before.json; $OA $AT/root/harness/odp mint --write > $AT/nc.txt; cmp -s $AM $AT/before.json && grep -q "^no change, still $(mintid)$" $AT/nc.txt && echo "PASS $1" || { echo "FAIL $1"; cat $AT/nc.txt | tail -1; FAILS=$((FAILS+1)); }; }
# churn: counter bump, wall-time stamp, whitespace reformat, verbatim move, Status: line -> no mint
sed -i -E "s/^- Sessions since last desk tidy:.*$/- Sessions since last desk tidy: 0 (recounted, dryrun)/" $AT/root/layers/rd/DESK.md; nochange "(k1) counter bump does not mint"
F=$AT/root/docs/LEARNINGS.md; printf '\nA zqdry sentence stamped 12:00 CET.\n' >> $F; $OA $AT/root/harness/odp mint --write > /dev/null
sed -i 's/12:00 CET/18:45 CET/' $F; nochange "(k2) wall-time-only edit does not mint"
sed -i 's/A zqdry sentence stamped/A  zqdry   sentence **stamped**/' $F; nochange "(k3) whitespace/emphasis reformat does not mint"
grep -v 'zqdry' $F > $F.tmp; { echo "A zqdry sentence stamped 18:45 CET."; cat $F.tmp; } > $F; rm $F.tmp; nochange "(k4) verbatim move of a line does not mint"
sed -i '0,/^Status:/s//Status: retimed 23:59 CET;/' $AT/root/layers/rd/DESK.md; nochange "(k5) Status: header bookkeeping does not mint"
# VERIFY: a committed og status snapshot with a proved hand-in
printf '{"takes":[{"cause":"pnp","task":"abcdefabcdef0000","hand_ins":[{"stage":"proved","result":"proved"}]}]}\n' > $AT/council/opengoat/sessions/pnp/2099-12-31-2300/status-end.json
(cd $AT/council && git add -A && git -c user.name=dryrun -c user.email=dryrun@example.invalid commit -qm v)
$OA $AT/root/harness/odp mint --write > /dev/null; ok "$(kinds)" "VERIFY" "(k6) a judged proof mints VERIFY"
nochange "(k6b) same verdict again: no mint (idempotent)"
# GROUND: a new sourced line (a source id not in the set before)
echo "- L9999 dryrun link, witness quoted (PMID 99999999)." >> $AT/root/docs/LEARNINGS.md
$OA $AT/root/harness/odp mint --write > /dev/null; ok "$(kinds)" "GROUND" "(k7) a newly sourced entry mints GROUND"
# SHAPE: a layout change (new heading)
echo "## Dryrun section" >> $AT/root/docs/LEARNINGS.md
$OA $AT/root/harness/odp mint --write > /dev/null; ok "$(kinds)" "SHAPE" "(k8) a layout change mints SHAPE"
# WITNESS then RESOLVE: an open item enters the ledger, then is closed (removed)
echo "- Open steps named, not assumed: dryrun contradiction between X and Y" >> $AT/root/layers/hunt/DESK.md
$OA $AT/root/harness/odp mint --write > /dev/null; ok "$(kinds)" "WITNESS" "(k9) a new open item mints WITNESS"
sed -i '/dryrun contradiction between X and Y/d' $AT/root/layers/hunt/DESK.md
$OA $AT/root/harness/odp mint --write > /dev/null; ok "$(kinds)" "RESOLVE" "(k10) closing a ledger item mints RESOLVE"
ok "$(mintid | cut -d- -f2)" "7" "(k11) seven mints: GENESIS, the k2 seed sentence, VERIFY, GROUND, SHAPE, WITNESS, RESOLVE (churn k1-k5 never counted)"
# ---- 9f. D-008 manifest format 2: AUTHOR kind, Lean PASS gate, stable ledger ids, format-change mint ----
echo; echo "## 9f. D-008: AUTHOR kind, .lean needs a PASS check log, stable ledger ids, format change"
$OA $AT/root/harness/odp mint --write > /dev/null   # settle any difference left by 9e
# AUTHOR: a sentence grounded in Steven's own word (turn id) is AUTHOR, never GROUND; a reworded one is SHAPE
echo "- Dryrun author sentence: the desk keeps its own books (Steven, t9999u)." >> $AT/root/docs/LEARNINGS.md
$OA $AT/root/harness/odp mint --write > /dev/null; ok "$(kinds)" "AUTHOR" "(k12) a sentence grounded in a turn-id [A] citation mints AUTHOR, not GROUND or SHAPE"
sed -i 's/Dryrun author sentence: the desk keeps its own books/Dryrun author sentence: the desk keeps its OWN books, reworded/' $AT/root/docs/LEARNINGS.md
$OA $AT/root/harness/odp mint --write > /dev/null; ok "$(kinds)" "SHAPE" "(k12b) rewording an author-grounded sentence (same anchor) is SHAPE, not a second AUTHOR"
echo "- Dryrun outside source (PMID 99999998) with Steven's word (t9998u)." >> $AT/root/docs/LEARNINGS.md
$OA $AT/root/harness/odp mint --write > /dev/null; ok "$(kinds)" "GROUND" "(k12c) a line with an outside source id stays GROUND (the turn id does not make it AUTHOR)"
# Lean: a .lean draft does not count; with a PASS log bound to its bytes it does; an edit after PASS voids it
mkdir -p $AT/root/lean/toolkit; LF=$AT/root/lean/toolkit/DryrunBrick.lean
leansha() { python3 -c "import hashlib,re;print(hashlib.sha256(re.sub(rb'\s+',b' ',open('$LF','rb').read())).hexdigest()[:16])"; }
printf 'theorem dryrun_k13 : True := trivial\n' > $LF; git -C $AT/root add -A   # the fixture is a git repo: odp reads git ls-files
nochange "(k13) a .lean draft with no check log is not a mint piece"
printf 'CHECK: FAIL\nfile: DryrunBrick.lean\nsha256: %s\n' "$(leansha)" > $LF.check
nochange "(k13b) a check log that says FAIL does not count"
printf 'CHECK: PASS\nfile: DryrunBrick.lean\nsha256: %s\nevidence: dryrun fixture\n' "$(leansha)" > $LF.check; git -C $AT/root add -A
$OA $AT/root/harness/odp mint --write > /dev/null; ok "$(kinds)" "SHAPE" "(k13c) the same .lean with a PASS log bound to its bytes mints SHAPE"
printf 'theorem dryrun_k13 : True := trivial\ntheorem dryrun_k13b : True := trivial\n' > $LF
$OA $AT/root/harness/odp mint --write > /dev/null; ok "$(kinds)" "SHAPE" "(k13d) editing the file voids the PASS (its atom leaves): SHAPE, never a silent keep"
# Ledger ids: an item with an id is one atom keyed by the id
echo "- Open steps named, not assumed: dryrun item one {Q-dryrun-001}; dryrun item two {Q-dryrun-002}" >> $AT/root/layers/hunt/DESK.md
$OA $AT/root/harness/odp mint --write > /dev/null; ok "$(kinds)" "WITNESS" "(k14) two new id'd open items mint WITNESS"
sed -i 's/dryrun item one {Q-dryrun-001}/dryrun item ONE, reworded and longer {Q-dryrun-001}/' $AT/root/layers/hunt/DESK.md
nochange "(k14b) rewording an id'd item is NOT a step (no false RESOLVE + WITNESS)"
sed -i 's/; dryrun item two {Q-dryrun-002}//' $AT/root/layers/hunt/DESK.md
$OA $AT/root/harness/odp mint --write > /dev/null; ok "$(kinds)" "RESOLVE" "(k14c) the id leaving the ledger is an exact RESOLVE"
ok "$(python3 -c "import json;d=json.load(open('$AM'));print(d['delta'].get('-L'),d['delta'].get('+L'))")" "1 None" "(k14d) RESOLVE removed exactly one ledger atom and added none"
# format change: a previous mint in format 1 (no manifest_format) is read in format 1; one SHAPE for the format; chain kept
$OA python3 - $AT/root/harness/odp $AM <<'PY'
import importlib.machinery, importlib.util, json, sys
L = importlib.machinery.SourceFileLoader("odpx", sys.argv[1]); sp = importlib.util.spec_from_loader("odpx", L); m = importlib.util.module_from_spec(sp); L.exec_module(m)
A, keys, h = m.manifest(1)
rec = json.load(open(sys.argv[2])); rec.pop("manifest_format", None); rec["atoms"] = keys; rec["manifest_sha256"] = h; rec["id"] = "mint-%d-%s" % (rec["mint"], h[:12])
json.dump(rec, open(sys.argv[2], "w"))
PY
PREV=$(mintid); $OA $AT/root/harness/odp mint --write > /dev/null
ok "$(kinds)" "SHAPE" "(k15) first mint after a format change carries one SHAPE for the format and no invented steps"
ok "$(python3 -c "import json;d=json.load(open('$AM'));print(d['previous']==('$PREV'),d['manifest_format'],d['format_change']['from'],d['format_change']['to'])")" "True 2 1 2" "(k15b) chain kept (previous = the old id), manifest_format 2, format_change 1 to 2 recorded"
nochange "(k15c) then format 2 is compared with format 2: no change, no mint"
ok "$(grep -cE "\[\"og\"|'og'|og-neon/bin/og|subprocess.*\.lean|lean --run" $HERE/odp)" 0 "(k16) odp still starts no og process and never runs Lean (it only reads *.lean.check logs)"

# ---- 9g. D-009: the true root G0 ----
echo; echo "## 9g. D-009: the true root G0 (GENESIS-class root beneath the chain), gated on the Lean root's PASS log, not on desk state"
RT=$AT/root; RL=$RT/lean/root; RF=$RT/harness/ROOT-G0.json; REAL_RL=$HERE/../lean/root
$OA $RT/harness/odp mint --write > /dev/null   # settle 9f
$OA $RT/harness/odp root --write > $AT/r1.txt; ok $? 3 "(r1) no root inputs: root refused"
ok "$(test -e $RF && echo 1 || echo 0)" 0 "(r1) no G0 written on refusal"
mkdir -p $RL; cp $REAL_RL/StevenHrovatRoot.lean $REAL_RL/StevenHrovatRoot.lean.check $REAL_RL/ROOT-LINE.md $RL/
mv $RL/StevenHrovatRoot.lean.check $AT/rootcheck.bak
$OA $RT/harness/odp root --write > $AT/r2.txt; ok $? 3 "(r2) no PASS check log: root refused"
grep -q "missing lean/root/StevenHrovatRoot.lean.check" $AT/r2.txt && echo "PASS (r2) reason names the missing log" || { echo "FAIL (r2) reason"; FAILS=$((FAILS+1)); }
cp $AT/rootcheck.bak $RL/StevenHrovatRoot.lean.check; echo "  'StevenHrovat.extra' depends on axioms: [sorryAx, StevenHrovat.root]" >> $RL/StevenHrovatRoot.lean.check
$OA $RT/harness/odp root --write > $AT/r3.txt; ok $? 3 "(r3) a check log naming sorryAx: root refused"
grep -q "beyond the branded root" $AT/r3.txt && echo "PASS (r3) reason names the extra axiom" || { echo "FAIL (r3) reason"; FAILS=$((FAILS+1)); }
cp $AT/rootcheck.bak $RL/StevenHrovatRoot.lean.check
printf 'namespace StevenHrovat\naxiom extra : False\nend StevenHrovat\n' >> $RL/StevenHrovatRoot.lean
$OA $RT/harness/odp root --write > $AT/r3b.txt; ok $? 3 "(r3b) an edited Lean root (second axiom, PASS no longer bound): root refused"
grep -q "exactly one axiom" $AT/r3b.txt && grep -q "no PASS check log bound" $AT/r3b.txt && echo "PASS (r3b) both reasons named" || { echo "FAIL (r3b) reasons"; FAILS=$((FAILS+1)); }
cp $REAL_RL/StevenHrovatRoot.lean $RL/
sed -i 's/"(DMP)!"}/"(DMP)"}/' $RL/ROOT-LINE.md
$OA $RT/harness/odp root --write > $AT/r3c.txt; ok $? 3 "(r3c) root line text changed: root refused"
cp $REAL_RL/ROOT-LINE.md $RL/
# (r4) a desk is pressing (tidy trigger), yet the root is written: the root is not a step
for i in 1 2 3 4 5 6; do mkdir -p $AT/sessions/rd/2100-01-01-000$i; done
$OA $RT/harness/odp check > /dev/null; ok $? 1 "(r4) fixture is pressing (rd tidy trigger)"
$OA $RT/harness/odp root --write > $AT/r4.txt; ok $? 0 "(r4) root written while a desk check fails (desk state does not gate G0)"
G0=$(python3 -c "import json;print(json.load(open('$RF'))['id'])"); echo "root: $G0"
case "$G0" in G0-[0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f]) echo "PASS (r4) id is G0-<12 hex>";; *) echo "FAIL (r4) id $G0"; FAILS=$((FAILS+1));; esac
ok "$(python3 -c "import json;d=json.load(open('$RF'));print(d['class'],d['kind'],len(d['inputs']))")" "GENESIS-root ROOT 3" "(r4) record is GENESIS-root, kind ROOT, three inputs"
rm -rf $AT/sessions/rd/2100-01-01-000*
cp $RF $AT/g0.json
$OA $RT/harness/odp root --write > $AT/r5.txt; ok $? 0 "(r5) same inputs again: exit 0"
grep -q "^no change, still $G0$" $AT/r5.txt && cmp -s $RF $AT/g0.json && echo "PASS (r5) no change, G0 file untouched" || { echo "FAIL (r5) G0 rewritten"; FAILS=$((FAILS+1)); }
# (r6) the next mint carries root: G0 and the ROOT kind; the one after carries root but not ROOT
$OA $RT/harness/odp mint --write > /dev/null; ok $? 0 "(r6) mint after G0 writes"
ok "$(python3 -c "import json;d=json.load(open('$AM'));print(d['root']=='$G0','ROOT' in d['kinds'],d['kinds'][0])")" "True True ROOT" "(r6) first mint after G0 carries root=G0 and kind ROOT"
nochange "(r6b) unchanged again: no mint (root unchanged)"
echo "- Dryrun sentence after the root." >> $RT/docs/LEARNINGS.md
$OA $RT/harness/odp mint --write > /dev/null
ok "$(python3 -c "import json;d=json.load(open('$AM'));print(d['root']=='$G0','ROOT' in d['kinds'])")" "True False" "(r6c) a later mint still carries root=G0, without ROOT"
# (r7) editing the Lean root after G0: root refuses, mint refuses, nothing written
cp $AM $AT/m-r7.json; echo "-- edit" >> $RL/StevenHrovatRoot.lean
$OA $RT/harness/odp root --write > /dev/null; ok $? 3 "(r7) edited root after G0: root refused"
cmp -s $RF $AT/g0.json && echo "PASS (r7) G0 never rewritten" || { echo "FAIL (r7) G0 changed"; FAILS=$((FAILS+1)); }
echo "- Dryrun r7 change." >> $RT/docs/LEARNINGS.md
$OA $RT/harness/odp mint --write > $AT/r7.txt; ok $? 3 "(r7) mint refused while the written root does not verify"
cmp -s $AM $AT/m-r7.json && echo "PASS (r7) no mint written" || { echo "FAIL (r7) mint written"; FAILS=$((FAILS+1)); }
cp $REAL_RL/StevenHrovatRoot.lean $RL/
# (r8) trace: the chain from git history, G0 beneath it
git -C $RT add -A; git -C $RT -c user.name=dryrun -c user.email=dryrun@example.invalid commit -qm r8
$OA $RT/harness/odp root --trace > $AT/r8.txt; ok $? 0 "(r8) trace exits 0"
grep -q "^$G0 .*beneath the chain" $AT/r8.txt && grep -q "broken: 0" $AT/r8.txt && grep -q "G0 inputs verify now: yes" $AT/r8.txt && echo "PASS (r8) G0 shown beneath the chain, no broken link, inputs verify" || { echo "FAIL (r8) trace"; cat $AT/r8.txt; FAILS=$((FAILS+1)); }
ok "$(grep -cE "\[\"og\"|'og'|og-neon/bin/og|subprocess.*\.lean|lean --run" $HERE/odp)" 0 "(r9) odp still starts no og process and never runs Lean"

if [ "${1:-}" = "--real" ]; then
  echo; echo "## 8. one tiny real call to each worker"
  echo "Reply with exactly one line: the word OK. Do nothing else, use no tools." > $S/briefs/tiny.md
  $C ask opus $S/briefs/tiny.md --session $S --show; $C ask neon $S/briefs/tiny.md --session $S --show --timeout 240
fi
echo; echo "failures: $FAILS"; exit $FAILS
