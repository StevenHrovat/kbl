"""G0 root-link verification.

KBL grounds PDL through the root record `harness/ROOT-G0.json`
(`G0-b992de3723fa`). The pass checks that record against itself (the id
is `G0-` plus the first 12 hex digits of `root_sha256`) and against any
`G0-…` id cited in the source. The pointer is stored on `meta` and is
not written back into the text. Created with AI assistance.
"""

from __future__ import annotations

import json
import re

from pdl.ir import add_finding

_G0 = re.compile(r"G0-[0-9a-f]{12}")


def load_root(path):
    with open(path, encoding="utf-8") as fh:
        data = json.load(fh)
    if not isinstance(data, dict) or "id" not in data or "root_sha256" not in data:
        raise ValueError(f"{path} is not a G0 root record")
    return data


def g0_root(doc, ctx=None):
    record = getattr(ctx, "root", None) if ctx is not None else None
    cited = []
    seen = set()
    for match in _G0.finditer(doc.source or ""):
        ident = match.group(0)
        if ident not in seen:
            seen.add(ident)
            cited.append(ident)
    info = {
        "id": None,
        "sha256": None,
        "cited": cited,
        "record_ok": False,
        "citations_ok": True,
        "verified": False,
    }
    if record:
        sha = str(record.get("root_sha256") or "")
        expected = "G0-" + sha[:12]
        info["id"] = record.get("id")
        info["sha256"] = sha
        info["axiom"] = record.get("axiom")
        info["root_line"] = record.get("root_line")
        if record.get("id") != expected or len(sha) != 64:
            info["record_ok"] = False
            add_finding(
                doc, "error", "g0-record",
                f"root record id {record.get('id')!r} does not match "
                f"G0- plus the first 12 hex digits of root_sha256 ({expected})",
            )
        else:
            info["record_ok"] = True
        for ident in cited:
            if ident != record.get("id"):
                info["citations_ok"] = False
                add_finding(
                    doc, "error", "g0-mismatch",
                    f"source cites {ident}, root record is {record.get('id')}",
                )
        if info["record_ok"] and info["citations_ok"]:
            info["verified"] = True
            for node in doc.walk():
                node.meta.g0_id = record.get("id")
            add_finding(
                doc, "info", "g0-verified",
                f"grounded through {record.get('id')}"
                + ("" if not cited else f" (cited: {', '.join(cited)})"),
            )
    elif cited:
        add_finding(
            doc, "warning", "g0-unverified",
            "source cites " + ", ".join(cited) + " but no root record was supplied",
        )
        info["citations_ok"] = False
    doc.meta.g0 = info
    doc.meta.g0_id = info["id"]
    return doc
