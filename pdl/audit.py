"""Audit records are kept. Supersede and retract move state forward.

A record tagged [A], [P], or [R], and every LINK, ANSWER, PIQ, READING,
and WITNESS, is an audit record. Hard-delete is refused. Created with
AI assistance.
"""

from __future__ import annotations

from pdl.problem import Problem, problem_type

AUDIT_KINDS = frozenset({"reading", "witness", "link", "answer", "piq"})
AUDIT_TAGS = frozenset({"A", "P", "R", "AI"})


def is_audit_record(node):
    if node is None:
        return False
    if node.kind in AUDIT_KINDS:
        return True
    tag = node.meta.tag or node.attrs.get("tag")
    return tag in AUDIT_TAGS


def refuse_hard_delete(node):
    """The supported way to drop a record from use. Audit records raise."""
    if is_audit_record(node):
        raise Problem(
            type=problem_type("audit-retained"),
            title="Audit records are not hard-deleted",
            status=409,
            detail=(
                f"{node.kind} {node.node_id() or ''} stays in the document. "
                "Use supersede or retract; both keep the original bytes."
            ),
            instance=node.node_id(),
            span=node.span,
        )
    node.deleted = True
    return node
