"""Command line for the PDL v1 library.

    python3 -m pdl parse FILE
    python3 -m pdl validate FILE
    python3 -m pdl roundtrip FILE
    python3 -m pdl to-html FILE
    python3 -m pdl from-html FILE
    python3 -m pdl collapse FILE --piq PIQ:name --sign + --magnitude 0.5 ...

Created with AI assistance.
"""

from __future__ import annotations

import argparse
import json
import sys

from pdl.html_adapter import from_html, to_html
from pdl.ir import CollapseError, ParseError
from pdl.parser import parse, read_source
from pdl.passes.piq_collapse import apply_collapse
from pdl.pipeline import analyse, context_for
from pdl.selser import serialize


def main(argv=None):
    parser = argparse.ArgumentParser(prog="pdl", description="PDL v1 parser, gate, and HTML adapter")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_parse = sub.add_parser("parse", help="print a JSON summary of the IR")
    p_parse.add_argument("file")

    p_val = sub.add_parser("validate", help="run Ek binding, G0 check, and the form gates")
    p_val.add_argument("file")
    p_val.add_argument("--root", help="path to a G0 root record JSON")
    p_val.add_argument("--no-repo", action="store_true", help="do not load sibling Ek files or ROOT-G0.json")

    p_rt = sub.add_parser("roundtrip", help="exit 1 unless serialize(parse(file)) is byte-identical")
    p_rt.add_argument("file")

    p_html = sub.add_parser("to-html", help="export HTML5 + RDFa")
    p_html.add_argument("file")
    p_html.add_argument("-o", "--output")

    p_from = sub.add_parser("from-html", help="import HTML5 + RDFa and print canonical PDL")
    p_from.add_argument("file")
    p_from.add_argument("-o", "--output")

    p_col = sub.add_parser("collapse", help="quarter-turn a viable PIQ into a LINK and an ANSWER")
    p_col.add_argument("file")
    p_col.add_argument("--piq", required=True)
    p_col.add_argument("--sign", required=True, choices=["+", "-"])
    p_col.add_argument("--magnitude", required=True, type=float)
    p_col.add_argument("--link-id", required=True)
    p_col.add_argument("--subject", required=True)
    p_col.add_argument("--verb", required=True)
    p_col.add_argument("--object", required=True)
    p_col.add_argument("--witness-tag", required=True, choices=["P", "A", "R", "AI"])
    p_col.add_argument("--witness-kind", default="check")
    p_col.add_argument("--witness-text", required=True)
    p_col.add_argument("--commit")
    p_col.add_argument("--path")
    p_col.add_argument("--pmid")
    p_col.add_argument("--answer-id")
    p_col.add_argument("--by")
    p_col.add_argument("--at")

    args = parser.parse_args(argv)
    try:
        if args.cmd == "parse":
            return _cmd_parse(args)
        if args.cmd == "validate":
            return _cmd_validate(args)
        if args.cmd == "roundtrip":
            return _cmd_roundtrip(args)
        if args.cmd == "to-html":
            return _cmd_to_html(args)
        if args.cmd == "from-html":
            return _cmd_from_html(args)
        if args.cmd == "collapse":
            return _cmd_collapse(args)
    except ParseError as exc:
        print(str(exc), file=sys.stderr)
        return 1
    except CollapseError as exc:
        print(str(exc), file=sys.stderr)
        return 1
    return 2


def _cmd_parse(args):
    doc = parse(read_source(args.file), filename=args.file)
    json.dump([_summary(s) for s in doc.statements()], sys.stdout, indent=2, ensure_ascii=False)
    sys.stdout.write("\n")
    return 0


def _cmd_validate(args):
    source = read_source(args.file)
    doc = parse(source, filename=args.file)
    if args.no_repo:
        from pdl.pipeline import Context
        ctx = Context()
    else:
        ctx = context_for(args.file)
    if args.root:
        from pdl.passes.g0_root import load_root
        ctx.root = load_root(args.root)
    analyse(doc, ctx)
    for finding in doc.findings:
        print(finding.format())
    errors = [f for f in doc.findings if f.severity == "error"]
    print(f"{len(doc.findings)} finding(s), {len(errors)} error(s)")
    return 1 if errors else 0


def _cmd_roundtrip(args):
    source = read_source(args.file)
    doc = parse(source, filename=args.file)
    out = serialize(doc)
    if out == source:
        print(f"byte-identical {len(source)} chars {args.file}")
        return 0
    print(f"roundtrip differs {args.file}", file=sys.stderr)
    print(_diff_hint(source, out), file=sys.stderr)
    return 1


def _cmd_to_html(args):
    doc = parse(read_source(args.file), filename=args.file)
    ctx = context_for(args.file)
    analyse(doc, ctx)
    text = to_html(doc, title=args.file)
    if args.output:
        with open(args.output, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(text)
    else:
        sys.stdout.write(text)
    return 0


def _cmd_from_html(args):
    text = read_source(args.file)
    doc = from_html(text)
    out = serialize(doc)
    if args.output:
        with open(args.output, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(out)
    else:
        sys.stdout.write(out)
    return 0


def _cmd_collapse(args):
    source = read_source(args.file)
    doc = parse(source, filename=args.file)
    ctx = context_for(args.file)
    # Bind terms before the gate stamps EMBEDDING. Do not run the collapse
    # pass twice: apply_collapse is the act itself.
    from pdl.passes.ek_bind import ek_bind
    ek_bind(doc, ctx)
    source_obj = None
    if args.pmid:
        source_obj = {"form": "pmid", "pmid": args.pmid}
    elif args.commit:
        source_obj = {"form": "commit", "commit": args.commit, "path": args.path}
    apply_collapse(
        doc,
        piq=args.piq,
        sign=args.sign,
        magnitude=args.magnitude,
        link_id=args.link_id,
        subject=args.subject,
        verb=args.verb,
        object=args.object,
        witness={
            "tag": args.witness_tag,
            "kind": args.witness_kind,
            "text": args.witness_text,
            "source": source_obj,
        },
        answer_id=args.answer_id,
        by=args.by,
        at=args.at,
    )
    sys.stdout.write(serialize(doc))
    return 0


def _summary(node):
    attrs = node.attrs
    item = {
        "kind": node.kind,
        "span": list(node.span) if node.span else None,
        "id": attrs.get("id"),
        "ring": node.meta.ring,
        "tag": attrs.get("tag") or node.meta.tag,
        "sign": attrs.get("sign"),
        "magnitude": attrs.get("magnitude"),
    }
    if node.kind == "ek":
        item["terms"] = [t.get("id") for t in attrs.get("terms") or []]
        item["hash"] = attrs.get("hash")
    if node.kind == "link":
        item["triple"] = [attrs.get("subject"), attrs.get("verb"), attrs.get("object")]
        item["witnesses"] = [
            {"tag": w.get("tag"), "kind": w.get("kind")} for w in attrs.get("witnesses") or []
        ]
    if node.kind == "reading":
        item["who"] = attrs.get("who")
        item["text"] = attrs.get("text")
    if node.kind == "piq":
        item["seems"] = attrs.get("seems")
        item["collapsed_to"] = attrs.get("collapsed_to")
        item["from_reading"] = attrs.get("from_reading")
    return {k: v for k, v in item.items() if v is not None}


def _diff_hint(source, out):
    limit = min(len(source), len(out))
    for i in range(limit):
        if source[i] != out[i]:
            return f"first difference at {i}: {source[max(0, i - 30):i + 30]!r} vs {out[max(0, i - 30):i + 30]!r}"
    return f"lengths {len(source)} vs {len(out)}"


if __name__ == "__main__":
    sys.exit(main())
