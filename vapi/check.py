#!/usr/bin/env python3
"""vapi/check.py: the form gate for vAPI endpoint files (vapi/README.md, section 5 and 10).

Checks FORM and BYTES only, not meaning (as PDL's gate does): required fields, the type and
state rules, and that every quoted piece of evidence really stands in its cited file at its cited
commit. It does not judge that an equivalence is the right one. Standard library only.
Created with AI assistance.
"""
import argparse, glob, os, re, subprocess, sys

REQUIRED = ["FROM", "TO", "MOVES", "CHANNEL", "BOUND", "STATE"]
EVKEYS = ("FAITHFUL", "NEED", "SEE")
TAGS = {"A", "P", "R", "AI"}
KNOWN_LAYERS = None  # filled from layers/*/ and warned about when missing


def tokenize(text):
    """Return statements: lists of tokens. Strings are ('S', value); words are ('W', value)."""
    toks, i, n = [], 0, len(text)
    stmts = []
    while i < n:
        c = text[i]
        if c.isspace():
            i += 1
        elif text.startswith("--", i):
            while i < n and text[i] != "\n":
                i += 1
        elif c == '"':
            j, buf = i + 1, []
            while j < n and text[j] != '"':
                if text[j] == "\\" and j + 1 < n:
                    buf.append(text[j + 1]); j += 2
                else:
                    buf.append(text[j]); j += 1
            if j >= n:
                raise ValueError("unterminated string")
            toks.append(("S", "".join(buf))); i = j + 1
        elif c == ";":
            stmts.append(toks); toks = []; i += 1
        else:
            j = i
            while j < n and not text[j].isspace() and text[j] not in ';"':
                j += 1
            toks.append(("W", text[i:j])); i = j
    if toks:
        raise ValueError("statement without a closing ';'")
    return stmts


def norm(s):
    return re.sub(r"\s+", " ", s.replace("\\", "")).strip()


def parse_stmt(stmt):
    t = list(stmt)
    # split glued "vapi:name :" forms: the id is a single word; ':' separate word, or glued to the id
    if len(t) < 3 or t[0] != ("W", "VAPI"):
        raise ValueError("statement does not start with VAPI")
    ep = {"evidence": [], "impl": [], "state": None, "note": None}
    pos = 1
    idw = t[pos][1]; pos += 1
    if idw.endswith(":"):
        idw = idw[:-1]
    elif pos < len(t) and t[pos] == ("W", ":"):
        pos += 1
    else:
        raise ValueError("expected ':' after the id")
    ep["id"] = idw
    if pos >= len(t) or t[pos][0] != "W":
        raise ValueError("missing type")
    ep["type"] = t[pos][1]; pos += 1
    keys = set(REQUIRED) | set(EVKEYS) | {"IMPL", "NOTE", "BOUND"}
    while pos < len(t):
        k = t[pos]
        if k[0] != "W" or k[1] not in keys:
            raise ValueError("unexpected token %r" % (k[1],))
        key = k[1]; pos += 1
        if key in ("FROM", "TO", "STATE"):
            ep[key.lower()] = t[pos][1]; pos += 1
            if key == "FROM":
                if t[pos] != ("W", "TO"):
                    raise ValueError("FROM must be followed by TO")
        elif key in ("MOVES", "CHANNEL", "NOTE"):
            ep[key.lower()] = t[pos][1]; pos += 1
        elif key == "BOUND":
            if t[pos] != ("W", "none_added"):
                raise ValueError("BOUND must be 'none_added'")
            ep["bound"] = t[pos + 1][1]; pos += 2
        elif key == "IMPL":
            irepo = "kbl"
            if t[pos] == ("W", "REPO"):
                irepo = t[pos + 1][1]; pos += 2
            if t[pos] != ("W", "COMMIT"):
                raise ValueError("IMPL needs COMMIT")
            h = t[pos + 1][1]; pos += 2
            paths = []
            while pos < len(t) and t[pos][0] == "W" and t[pos][1] not in keys:
                paths.append(t[pos][1]); pos += 1
            ep["impl"].append((irepo, h, paths))
        else:  # evidence
            m = re.fullmatch(r"\[(\w+)\]", t[pos][1]); pos += 1
            if not m or m.group(1) not in TAGS:
                raise ValueError("bad tag in %s" % key)
            tag = m.group(1)
            kind = t[pos][1]; pos += 1
            repo, commit, path, url = "kbl", None, None, None
            if t[pos] == ("W", "REPO"):
                repo = t[pos + 1][1]; pos += 2
            if t[pos] == ("W", "COMMIT"):
                commit, path = t[pos + 1][1], t[pos + 2][1]; pos += 3
            elif t[pos] == ("W", "URL"):
                url = t[pos + 1][1]; repo = "url"; pos += 2
            elif t[pos] == ("W", "BOX"):
                path = t[pos + 1][1]; repo = "box"; pos += 2
            else:
                raise ValueError("evidence needs COMMIT, URL or BOX")
            span = None
            if pos < len(t) and t[pos][0] == "W" and t[pos][1].startswith("@"):
                m2 = re.fullmatch(r"@(\d+)\.\.(\d+)", t[pos][1])
                if not m2:
                    raise ValueError("bad span")
                span = (int(m2.group(1)), int(m2.group(2))); pos += 1
            if pos >= len(t) or t[pos][0] != "S":
                raise ValueError("evidence needs a quoted string")
            q = t[pos][1]; pos += 1
            ep["evidence"].append(dict(key=key, tag=tag, kind=kind, repo=repo, commit=commit,
                                       path=path, url=url, span=span, quote=q))
    return ep


def git_show(root, commit, path):
    r = subprocess.run(["git", "-C", root, "show", "%s:%s" % (commit, path)],
                       capture_output=True, text=True)
    return r.stdout if r.returncode == 0 else None


def verify(ev, roots):
    if ev["repo"] in ("url", "box"):
        return "unverified", "%s source" % ev["repo"]
    root = roots.get(ev["repo"])
    if root is None:
        return "unverified", "repo %s not given" % ev["repo"]
    text = git_show(root, ev["commit"], ev["path"])
    if text is None:
        return "FAIL", "cannot read %s@%s:%s" % (ev["repo"], ev["commit"], ev["path"])
    q = norm(ev["quote"])
    lines = text.split("\n")
    if ev["span"]:
        a, b = ev["span"]
        seg = norm("\n".join(lines[a - 1:b]))
        return ("ok", "") if q in seg else ("FAIL", "quote not in lines %d..%d" % (a, b))
    flat = norm(text)
    if q in flat:
        # report the line where the first 40 chars start, to help add a span
        head = norm(ev["quote"])[:40]
        for i, ln in enumerate(lines, 1):
            if head in norm(ln):
                return "ok", "line %d" % i
        return "ok", ""
    return "FAIL", "quote not found"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", action="append", default=[], help="name=path of a git repo")
    ap.add_argument("files", nargs="*")
    a = ap.parse_args()
    here = os.path.dirname(os.path.abspath(__file__))
    kbl = os.path.dirname(here)
    roots = {"kbl": kbl}
    for r in a.root:
        k, v = r.split("=", 1); roots[k] = v
    files = a.files or sorted(glob.glob(os.path.join(here, "endpoints", "*.vapi")))
    layers_dir = os.path.join(kbl, "layers")
    have_layers = set(os.listdir(layers_dir)) if os.path.isdir(layers_dir) else set()
    have_ek = {l for l in have_layers if os.path.exists(os.path.join(layers_dir, l, "ek.pdl"))}
    fails, warns, eps, counts = 0, 0, [], {"ok": 0, "unverified": 0, "FAIL": 0}
    for f in files:
        try:
            stmts = tokenize(open(f, encoding="utf-8").read())
        except ValueError as e:
            print("FAIL %s: %s" % (f, e)); fails += 1; continue
        for st in stmts:
            try:
                eps.append((f, parse_stmt(st)))
            except (ValueError, IndexError) as e:
                print("FAIL %s: cannot parse a statement: %s" % (os.path.basename(f), e)); fails += 1
    seen = set()
    for f, ep in eps:
        b, i = os.path.basename(f), ep["id"]
        errs = []
        if not re.fullmatch(r"vapi:[a-z0-9][a-z0-9-]*", i): errs.append("id must be vapi:<token>")
        if i in seen: errs.append("duplicate id")
        seen.add(i)
        if ep["type"] not in ("perelman", "vii"): errs.append("type must be perelman or vii")
        for k in ("from", "to", "moves", "channel", "bound", "state"):
            if not ep.get(k): errs.append("missing %s" % k.upper())
        for k in ("from", "to"):
            v = ep.get(k) or ""
            if not (v == "E0" or re.fullmatch(r"ek:[a-z0-9-]+", v)): errs.append("%s must be E0 or ek:<layer>" % k.upper())
            elif v.startswith("ek:"):
                l = v[3:]
                if l not in have_ek:
                    print("WARN %s: %s: layer %s has no layers/%s/ek.pdl yet" % (b, i, l, l)); warns += 1
        if ep.get("from") == "E0" and ep.get("to") == "E0": errs.append("one side must be an Ek")
        if ep.get("from") != "E0" and ep.get("to") != "E0": errs.append("one side must be E0 (star topology)")
        if ep.get("state") not in ("open", "minted"): errs.append("STATE must be open or minted")
        if ep.get("channel") and not ep["channel"].startswith("gg:"): errs.append("CHANNEL must start with gg:")
        faithful = [e for e in ep["evidence"] if e["key"] == "FAITHFUL"]
        needs = [e for e in ep["evidence"] if e["key"] == "NEED"]
        if ep["type"] == "perelman" and not faithful: errs.append("perelman endpoint needs a FAITHFUL witness")
        if ep.get("state") == "minted":
            if not any(e["tag"] in ("A", "P") for e in needs): errs.append("minted needs a NEED tagged [A] or [P]")
            if not ep["impl"]: errs.append("minted needs an IMPL")
        for irepo, ih, ipaths in ep["impl"]:
            if not ipaths: errs.append("IMPL names no path")
            for ip in ipaths:
                if irepo not in roots: print("note %s: %s: IMPL %s unverified (repo %s not given)" % (b, i, ip, irepo))
                elif git_show(roots[irepo], ih, ip) is None: errs.append("IMPL path not at that commit: %s@%s:%s" % (irepo, ih, ip))
        for e in ep["evidence"]:
            st, why = verify(e, roots)
            counts[st] += 1
            if st == "FAIL": errs.append("%s quote: %s (%s@%s %s)" % (e["key"], why, e["repo"], e["commit"], e["path"]))
            elif st == "unverified": print("note %s: %s: %s quote unverified (%s)" % (b, i, e["key"], why))
        for e in errs:
            print("FAIL %s: %s: %s" % (b, i, e)); fails += 1
        ep["parked"] = ep.get("state") == "open" and not needs
    n_min = sum(1 for _, e in eps if e.get("state") == "minted")
    n_park = sum(1 for _, e in eps if e.get("parked"))
    print("\n%d endpoints: %d minted, %d open (%d parked, %d with a tied NEED)" %
          (len(eps), n_min, len(eps) - n_min, n_park, len(eps) - n_min - n_park))
    print("quotes: %d ok, %d unverified, %d failed; %d warnings" % (counts["ok"], counts["unverified"], counts["FAIL"], warns))
    print("FORM/BYTES ONLY: this does not check that any equivalence or channel is the right one.")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
