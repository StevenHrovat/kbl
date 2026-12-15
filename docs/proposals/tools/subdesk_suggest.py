#!/usr/bin/env python3
"""subdesk_suggest.py -- READ-ONLY suggestion helper for the Sub-Desk how-to draft.

Reads a desk's books and prints SUGGESTED groupings of its links / rows.
It never writes, moves or edits any file; it prints to stdout only.
A suggestion is not a decision: the desk itself decides what, if anything, to adopt.

Usage:
  python3 docs/proposals/tools/subdesk_suggest.py --kbl . --desk rd
  python3 docs/proposals/tools/subdesk_suggest.py --kbl . --desk hunt      (or pnp)
  python3 docs/proposals/tools/subdesk_suggest.py --kbl . --desk rd --lex blood lymph glymphatic plasma BBB

Method (rd):
  * one record per link entry (### L<n>[a-z]?. heading, or a list item "- **L<n>** (PMID ...)"
    for links written without a heading), body = lines up to the next heading / link item;
  * each record gets: its Q ids (Q-rdhunt-*, Q-deskrd-*), its hop label from its heading
    ("hop N", "DESK section 8", "E1"), and lexical topic tokens from its heading;
  * links are joined (union-find) when they share a Q id, or when they are co-mentioned as
    a pair "L<a>/L<b>" or "L<a>-L<b>" in the same text, or share a rare lexical token;
  * groups are printed with the reasons that joined them, plus the open-step ids inside.

Python 3 standard library only. Created with AI assistance.
"""
import argparse, collections, os, re, sys

LINK_HEAD = re.compile(r"^###\s+(L\d+[a-z]?)\.\s*(.*)$")
LINK_ITEM = re.compile(r"^\s*[-*]\s+\*\*(L\d+[a-z]?)\*\*\s*\(PMID")
ANY_HEAD = re.compile(r"^#{1,3}\s")
QID = re.compile(r"\bQ-(?:rdhunt|deskrd|deskpnp|deskhunt)-\d{3}\b")
PAIR = re.compile(r"\bL(\d+[a-z]?)\s*(?:/|\u2013|-)\s*L(\d+[a-z]?)\b")
PMID = re.compile(r"\bPMID\s*(\d{7,8})\b")
ROWID = re.compile(r"\b[0-9a-f]{12}\b")

STOP = set("""the a an of and or in on to for with by from at as is are was were be been not no
vs than that this those these it its into per via only also more less one two three all any each
new session rd hunt pnp council run phase yes r lower higher up down hd huntingtin htt mutant mhtt
human mouse cell cells mice model models study patients control controls patient associated with
does not same system hop side witness source sources named open closed link links joined join
""".split())


def tokens(text):
    words = re.findall(r"[A-Za-z][A-Za-z0-9\-]{2,}", text.lower())
    return {w for w in words if w not in STOP and not re.fullmatch(r"l\d+[a-z]?", w)}


class UF:
    def __init__(self):
        self.p = {}
    def find(self, x):
        self.p.setdefault(x, x)
        while self.p[x] != x:
            self.p[x] = self.p[self.p[x]]
            x = self.p[x]
        return x
    def union(self, a, b):
        ra, rb = self.find(a), self.find(b)
        if ra != rb:
            self.p[rb] = ra


def read_rd(kbl):
    path = os.path.join(kbl, "layers/rd/hunt-hd-aspirin-chlorate.md")
    lines = open(path, encoding="utf-8").read().split("\n")
    recs, cur = {}, None
    for i, line in enumerate(lines, 1):
        m = LINK_HEAD.match(line) or LINK_ITEM.match(line)
        if m:
            cur = m.group(1)
            recs.setdefault(cur, {"id": cur, "line": i, "head": line.strip(), "body": []})
            recs[cur]["body"].append(line)
            continue
        if ANY_HEAD.match(line):
            cur = None
            continue
        if cur:
            recs[cur]["body"].append(line)
    for r in recs.values():
        text = "\n".join(r["body"])
        r["text"] = text
        r["q"] = set(QID.findall(text))
        r["pmid"] = sorted(set(PMID.findall(text)))
        hops = set(re.findall(r"\bhop\s+(\d)\b", r["head"], re.I))
        if "DESK section 8" in r["head"]:
            hops.add("DESK-8")
        if re.search(r"\bE1\b", r["head"]):
            hops.add("E1")
        r["hop"] = hops
        r["tok"] = tokens(r["head"])
    return path, recs, lines


def group_rd(recs, lines, use_pairs=False, use_tokens=True, min_size=2, max_size=12, rare_max=4):
    uf = UF()
    why = collections.defaultdict(set)
    ids = list(recs)
    for i in ids:
        uf.find(i)
    # 1. shared open-step / question id
    byq = collections.defaultdict(list)
    for i, r in recs.items():
        for q in r["q"]:
            byq[q].append(i)
    for q, members in byq.items():
        if 2 <= len(members) <= max_size * 2:
            for m in members[1:]:
                uf.union(members[0], m)
            for m in members:
                why[m].add("Q:" + q)
    # 2. co-mention as a pair anywhere in the hunt file ("L280/L281", "L72-L76", "L72, L74")
    norm = {i for i in ids}
    for ln in (lines if use_pairs else []):
        for a, b in PAIR.findall(ln):
            a, b = "L" + a, "L" + b
            if a in norm and b in norm and a != b:
                uf.union(a, b)
                why[a].add("pair:" + b)
                why[b].add("pair:" + a)
    # 3. shared rare lexical token in the heading (shared source family / topic word)
    bytok = collections.defaultdict(list)
    for i, r in recs.items():
        for t in r["tok"]:
            bytok[t].append(i)
    for t, members in (bytok.items() if use_tokens else []):
        if 2 <= len(members) <= rare_max:
            for m in members[1:]:
                uf.union(members[0], m)
            for m in members:
                why[m].add("tok:" + t)
    groups = collections.defaultdict(list)
    for i in ids:
        groups[uf.find(i)].append(i)
    out = []
    for g in groups.values():
        if len(g) < min_size:
            continue
        g.sort(key=lambda x: (int(re.match(r"L(\d+)", x).group(1)), x))
        out.append(g)
    out.sort(key=lambda g: -len(g))
    return out, why


def keynum(x):
    return (int(re.match(r"L(\d+)", x).group(1)), x)


def report_rd(kbl, lex):
    path, recs, lines = read_rd(kbl)
    print(f"# rd: {len(recs)} link records parsed from {path}")
    for label, kw in (("A. shared Q id only", dict(use_tokens=False)),
                      ("B. shared Q id + shared rare heading token (token in 2..4 headings)", dict(use_tokens=True)),
                      ("C. B + co-mention pairs L<a>/L<b> or L<a>-L<b> anywhere in the file", dict(use_tokens=True, use_pairs=True))):
        groups, why = group_rd(recs, lines, **kw)
        sizes = sorted((len(g) for g in groups), reverse=True)
        print(f"# pass {label}: {len(groups)} groups; sizes {sizes[:12]}")
    print("\n# detail of pass A (shared Q id only)")
    groups, why = group_rd(recs, lines, use_tokens=False)
    grouped = sum(len(g) for g in groups)
    print(f"# suggested groups (>=2 members): {len(groups)}; links in a group: {grouped}; ungrouped: {len(recs)-grouped}")
    for n, g in enumerate(groups, 1):
        qs = sorted(set().union(*[recs[i]["q"] for i in g]))
        hops = sorted(set().union(*[recs[i]["hop"] for i in g]))
        flag = "  [OVER SIZE BOUND 12: candidate split]" if len(g) > 12 else ""
        print(f"\n## suggestion S{n}: {len(g)} links{flag}")
        print("   members:", ", ".join(g))
        print("   Q ids in members:", ", ".join(qs) or "-")
        print("   hop labels in headings:", ", ".join(hops) or "-")
        for i in g:
            w = sorted(why[i])
            pm = ",".join(recs[i]["pmid"][:3]) or "-"
            print(f"   - {i} (line {recs[i]['line']}; PMID {pm}) joined by: {', '.join(w[:6])}")
    if lex:
        print("\n# lexical view for words:", " ".join(lex))
        pat = re.compile("|".join(re.escape(w) for w in lex), re.I)
        hits = [i for i in sorted(recs, key=keynum) if pat.search(recs[i]["head"] + "\n" + recs[i]["text"])]
        hh = [i for i in hits if pat.search(recs[i]["head"])]
        print(f"   ({len(hh)} of them match in the heading itself: {', '.join(hh)})")
        print(f"   {len(hits)} link headings match:")
        for i in hits:
            print(f"   - {i} (line {recs[i]['line']}; PMID {','.join(recs[i]['pmid'][:2]) or '-'}): {recs[i]['head'][:150]}")


def report_rows(kbl, desk):
    """hunt / pnp: rows are 12-hex hub row ids; group row ids by the Q-desk token of the
    state-block item they sit in, and by lean/toolkit README section that names them."""
    path = os.path.join(kbl, f"layers/{desk}/DESK.md")
    text = open(path, encoding="utf-8").read().split("\n")
    start = next((i for i, l in enumerate(text) if l.startswith("### Desk state block")), None)
    if start is None:
        sys.exit("no state block found")
    block = []
    for l in text[start + 1:]:
        if l.startswith("## "):
            break
        block.append(l)
    items = []
    for l in block:
        if l.startswith("- "):
            label = l[2:].split(":", 1)[0][:60]
            for piece in re.split(r";\s(?=[^;]*\{Q-)", l):
                items.append((label, piece))
            # also split on tokens generally
    byq = collections.defaultdict(set)
    allrows = set()
    for l in block:
        # split the line into segments each ending in a {Q-...} token
        segs = re.split(r"(\{Q-[a-z0-9\-]+\})", l)
        cur = ""
        for s in segs:
            if re.fullmatch(r"\{Q-[a-z0-9\-]+\}", s):
                for r in ROWID.findall(cur):
                    byq[s].add(r)
                cur = ""
            else:
                cur += s
        allrows |= set(ROWID.findall(l))
    readme = os.path.join(kbl, "lean/toolkit/README.md")
    bysec = collections.defaultdict(set)
    sec = None
    for l in open(readme, encoding="utf-8"):
        m = re.match(r"^###\s+(2[a-z]{1,2})\.", l)
        if m:
            sec = m.group(1)
        elif l.startswith("#"):
            sec = None
        if sec:
            for r in ROWID.findall(l):
                if r in allrows:
                    bysec[sec].add(r)
    print(f"# {desk}: {len(allrows)} distinct hub row ids in the DESK state block ({path})")
    print("\n## by open-step token {Q-...} (state-block segment ending in the token)")
    for q in sorted(byq):
        rows = sorted(byq[q])
        if rows:
            print(f"   {q}: {len(rows)} rows: {', '.join(rows)}")
    print("\n## by lean/toolkit README section (2xx) naming the row")
    multi = {s: r for s, r in bysec.items() if len(r) >= 2}
    for s in sorted(multi):
        print(f"   README {s}: {len(multi[s])} rows: {', '.join(sorted(multi[s]))}")
    covered = set().union(*byq.values()) if byq else set()
    print(f"\n# rows not under any Q token segment: {len(allrows - covered)}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--kbl", default=".")
    ap.add_argument("--desk", choices=["rd", "hunt", "pnp"], default="rd")
    ap.add_argument("--lex", nargs="*", default=None)
    a = ap.parse_args()
    if a.desk == "rd":
        report_rd(a.kbl, a.lex)
    else:
        report_rows(a.kbl, a.desk)


if __name__ == "__main__":
    main()
