"""Resource commands for a PDL document.

Resources are Document, Record, Ek, PIQ, and Link. The commands are
`validate`, `collapse`, `supersede`, and `retract`. None of them
hard-deletes an audit record. Created with AI assistance.
"""

from __future__ import annotations

from pdl.audit import is_audit_record, refuse_hard_delete
from pdl.concurrency import check_preconditions, document_etag
from pdl.idempotency import begin_operation, commit_operation, fingerprint
from pdl.ir import Node, stamp_document
from pdl.problem import Problem, problem_type
from pdl.passes.piq_collapse import apply_collapse

RESOURCES = ("Document", "Record", "Ek", "PIQ", "Link")
COMMANDS = ("validate", "collapse", "supersede", "retract")

_RESOURCE_OF = {
    "document": "Document",
    "ek": "Ek",
    "term": "Ek",
    "piq": "PIQ",
    "link": "Link",
    "reading": "Record",
    "witness": "Record",
    "answer": "Record",
    "say": "Record",
    "transition": "Record",
}


def resource_name(node):
    return _RESOURCE_OF.get(node.kind, "Record" if is_audit_record(node) else node.kind)


class Document:
    """The document resource. Commands are methods; the node stays the IR."""

    def __init__(self, node):
        self.node = stamp_document(node)

    def etag(self):
        return document_etag(self.node)

    def validate(self, ctx=None):
        from pdl.pipeline import analyse
        return analyse(self.node, ctx)

    def collapse(self, **kwargs):
        return apply_collapse(self.node, **kwargs)

    def supersede(self, target, successor, *, reason, witness, **kwargs):
        return supersede(
            self.node, target, successor, reason=reason, witness=witness, **kwargs,
        )

    def retract(self, target, *, reason, witness, **kwargs):
        return retract(self.node, target, reason=reason, witness=witness, **kwargs)

    def add_record(self, node, **kwargs):
        return add_record(self.node, node, **kwargs)


def add_record(doc, node, *, idempotency_key=None, if_match=None, if_none_match=None):
    """Insert one record. A replay of the same key or the same id returns the first one."""
    stamp_document(doc)
    check_preconditions(doc, if_match=if_match, if_none_match=if_none_match)
    ident = node.attrs.get("id")
    fp = fingerprint({"op": "add_record", "kind": node.kind, "id": ident, "attrs": _plain(node.attrs)})
    store_key, prior = begin_operation(doc, idempotency_key, fp)
    if prior:
        found = doc.find_id(prior["result"]["id"]) if prior["result"].get("id") else None
        return found or node
    if ident:
        existing = doc.find_id(ident)
        if existing is not None and existing.kind == node.kind:
            commit_operation(doc, store_key, fp, {"id": ident, "kind": node.kind})
            return existing
    if node.meta.record_state is None:
        node.meta.record_state = "active"
    doc.insert_before(node, None, separator="\n")
    commit_operation(doc, store_key, fp, {"id": ident, "kind": node.kind})
    return node


def supersede(
    doc, target, successor, *, reason, witness,
    idempotency_key=None, if_match=None, if_none_match=None,
):
    """Point `target` at `successor`. The target's bytes stay in the document."""
    return _transition(
        doc, "supersede", target, reason=reason, witness=witness, successor=successor,
        idempotency_key=idempotency_key, if_match=if_match, if_none_match=if_none_match,
    )


def retract(
    doc, target, *, reason, witness,
    idempotency_key=None, if_match=None, if_none_match=None,
):
    """Mark `target` retracted. The original record is still serialized."""
    return _transition(
        doc, "retract", target, reason=reason, witness=witness, successor=None,
        idempotency_key=idempotency_key, if_match=if_match, if_none_match=if_none_match,
    )


def reconcile_transitions(doc):
    """Copy parsed SUPERSEDE / RETRACT statements onto their targets' meta."""
    for node in doc.statements():
        if node.kind != "transition":
            continue
        _apply_transition_meta(doc, node)
    return doc


def _transition(
    doc, op, target, *, reason, witness, successor,
    idempotency_key, if_match, if_none_match,
):
    stamp_document(doc)
    check_preconditions(doc, if_match=if_match, if_none_match=if_none_match)
    _require_reason_and_witness(reason, witness)
    fp = fingerprint({
        "op": op,
        "target": target,
        "successor": successor,
        "reason": reason,
        "witness": witness,
    })
    store_key, prior = begin_operation(doc, idempotency_key, fp)
    if prior:
        return _existing_transition(doc, prior["result"])
    record = doc.find_id(target)
    if record is None or not is_audit_record(record):
        raise Problem(
            type=problem_type("not-found"),
            title="Record not found",
            status=404,
            detail=f"no audit record {target}",
            instance=target,
        )
    if successor is not None and doc.find_id(successor) is None:
        raise Problem(
            type=problem_type("not-found"),
            title="Successor not found",
            status=404,
            detail=f"supersede successor {successor} is not in this document",
            instance=successor,
        )
    state = "superseded" if op == "supersede" else "retracted"
    if record.meta.record_state in ("superseded", "retracted"):
        same = (
            record.meta.record_state == state
            and (op != "supersede" or record.meta.superseded_by == successor)
            and (record.meta.transition or {}).get("reason") == reason
        )
        existing = _find_transition(doc, op, target)
        if same and existing is not None:
            commit_operation(doc, store_key, fp, {"op": op, "target": target})
            return {"transition": existing, "record": record, "replayed": True}
        raise Problem(
            type=problem_type("conflict"),
            title="Conflict",
            status=409,
            detail=f"{target} is already {record.meta.record_state}",
            instance=target,
        )
    node = _transition_node(op, target, successor, reason, witness, idempotency_key)
    # Meta only. The original statement is not marked dirty and is not deleted.
    record.meta.record_state = state
    record.meta.superseded_by = successor
    record.meta.transition = {
        "op": op,
        "reason": reason,
        "witness": witness,
        "successor": successor,
        "idempotency_key": idempotency_key,
    }
    doc.insert_before(node, None, separator="\n")
    commit_operation(doc, store_key, fp, {"op": op, "target": target})
    return {"transition": node, "record": record, "replayed": False}


def _transition_node(op, target, successor, reason, witness, idempotency_key):
    node = Node("transition")
    node.attrs = {
        "op": op,
        "target": target,
        "successor": successor,
        "reason": reason,
        "witnesses": [_witness_attrs(witness)],
        "idempotency_key": idempotency_key,
        "id": f"{op}:{target}",
    }
    node.meta.ring = "GG"
    node.meta.can_change_sign = False
    node.meta.can_collapse = False
    node.meta.can_witness = False
    node.meta.record_state = "active"
    return node


def _apply_transition_meta(doc, node):
    from pdl.ir import add_finding
    target = doc.find_id(node.attrs.get("target"))
    if target is None:
        add_finding(
            doc, "error", "transition-target",
            f"{node.attrs.get('op')} names {node.attrs.get('target')}, which is not in this document",
            node,
        )
        return
    op = node.attrs.get("op")
    target.meta.record_state = "superseded" if op == "supersede" else "retracted"
    target.meta.superseded_by = node.attrs.get("successor")
    witnesses = node.attrs.get("witnesses") or []
    target.meta.transition = {
        "op": op,
        "reason": node.attrs.get("reason"),
        "witness": witnesses[0] if witnesses else None,
        "successor": node.attrs.get("successor"),
    }


def _existing_transition(doc, result):
    node = _find_transition(doc, result.get("op"), result.get("target"))
    record = doc.find_id(result.get("target"))
    return {"transition": node, "record": record, "replayed": True}


def _find_transition(doc, op, target):
    for node in doc.statements():
        if node.kind == "transition" and node.attrs.get("op") == op and node.attrs.get("target") == target:
            return node
    return None


def _require_reason_and_witness(reason, witness):
    if not isinstance(reason, str) or not reason.strip():
        raise Problem(
            type=problem_type("transition-refused"),
            title="Transition refused",
            status=422,
            detail="a state transition needs a reason",
        )
    tag = (witness or {}).get("tag")
    if tag not in ("A", "P"):
        raise Problem(
            type=problem_type("transition-refused"),
            title="Transition refused",
            status=422,
            detail="a state transition needs an [A] or [P] witness",
        )
    if not (witness or {}).get("text"):
        raise Problem(
            type=problem_type("transition-refused"),
            title="Transition refused",
            status=422,
            detail="the transition witness needs verbatim text",
        )
    if tag == "A" and not witness.get("source"):
        raise Problem(
            type=problem_type("transition-refused"),
            title="Transition refused",
            status=422,
            detail="an [A] transition witness needs a source",
        )


def _witness_attrs(witness):
    return {
        "tag": witness["tag"],
        "kind": witness.get("kind") or ("author_words" if witness["tag"] == "A" else "source_quote"),
        "text": witness["text"],
        "source": witness.get("source"),
        "span_range": witness.get("span_range"),
    }


def _plain(attrs):
    out = {}
    for key, value in attrs.items():
        if key.endswith("_node") or hasattr(value, "kind") and hasattr(value, "span"):
            continue
        out[key] = value
    return out
