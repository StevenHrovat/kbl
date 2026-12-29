"""PIQ quarter-turn.

The CHECK of a viable PIQ is the π/2 act (PDL v0.4.1 sections 4.2.1 and
5.4). It is not a resting phase. On success the pass writes a signed
LINK, points the PIQ at it with COLLAPSED TO, and keeps the spent
reading in the GG ring as an ANSWER whose EMBEDDING the gate stamps.
The reading's own bytes are not edited. `[R]` or `[AI]` alone cannot
collapse a PIQ. Created with AI assistance.
"""

from __future__ import annotations

from pdl.ir import CollapseError, Node
from pdl.passes.ek_bind import embedding_for


def piq_collapse(doc, ctx=None):
    specs = list(getattr(ctx, "collapses", None) or [])
    if not specs:
        return doc
    for spec in specs:
        apply_collapse(doc, **spec)
    ctx.collapses = []
    return doc


def apply_collapse(
    doc, *, piq, sign, magnitude, link_id, subject, verb, object,
    witness, answer_id=None, check=None, by=None, at=None,
    idempotency_key=None, if_match=None, if_none_match=None,
):
    """Collapse one PIQ. A retry with the same body does not add another LINK or ANSWER."""
    from pdl.concurrency import check_preconditions
    from pdl.idempotency import begin_operation, commit_operation, fingerprint

    check_preconditions(doc, if_match=if_match, if_none_match=if_none_match)
    answer_id = answer_id or _default_answer_id(piq)
    fp = fingerprint({
        "op": "collapse",
        "piq": piq,
        "sign": sign,
        "magnitude": magnitude,
        "link_id": link_id,
        "subject": subject,
        "verb": verb,
        "object": object,
        "witness": witness,
        "answer_id": answer_id,
        "check": check,
        "by": by,
        "at": at,
    })
    store_key, prior = begin_operation(doc, idempotency_key, fp)
    if prior:
        return _replay(doc, prior["result"])
    node = _find_piq(doc, piq)
    if node.attrs.get("collapsed_to"):
        if (
            node.attrs.get("collapsed_to") == link_id
            and doc.find_id(link_id) is not None
            and doc.find_id(answer_id) is not None
        ):
            result = {
                "link_id": link_id,
                "answer_id": answer_id,
                "embedding": doc.find_id(answer_id).attrs.get("embedding"),
            }
            commit_operation(doc, store_key, fp, result)
            return _replay(doc, result)
        raise CollapseError(f"{node.attrs['id']} is already collapsed")
    _refuse_early(node, sign, magnitude, witness)
    emb = embedding_for(doc, subject, object)
    witness_attrs = {
        "tag": witness["tag"],
        "kind": witness.get("kind") or "check",
        "text": witness["text"],
        "source": witness.get("source"),
        "span_range": witness.get("span_range"),
    }
    link = Node("link")
    link.attrs = {
        "id": link_id,
        "sign": sign,
        "magnitude": magnitude,
        "subject": subject,
        "verb": verb,
        "object": object,
        "witnesses": [witness_attrs],
        "bears_on": [node.attrs["from_reading"]] if node.attrs.get("from_reading") else [],
        "given": None,
        "scope": None,
        "context": None,
        "session": None,
        "echo": None,
    }
    link.meta.sign = sign
    link.meta.magnitude = magnitude
    link.meta.ring = "IM"
    link.meta.g0_id = doc.meta.g0_id

    answer = Node("answer")
    answer.attrs = {
        "id": answer_id,
        "of": node.attrs["id"],
        "from_reading": node.attrs.get("from_reading"),
        "link": link_id,
        "check": check if check is not None else node.attrs.get("check"),
        "by": by,
        "at": at,
        "embedding": emb,
    }
    answer.meta.ring = "GG"
    answer.meta.embedding = emb
    answer.meta.can_change_sign = False
    answer.meta.can_collapse = False
    answer.meta.can_witness = False
    answer.meta.g0_id = doc.meta.g0_id

    # Mutations only after every refusal has been decided.
    node.attrs["collapsed_to"] = link_id
    node.meta.piq_state = "collapsed_true" if sign == "+" else "collapsed_false"
    node.meta.quarter_turn = True
    # Section 4.3 order: COLLAPSED TO comes before FROM READING.
    semi = next(
        (c for c in node.children if c.kind in ("from_reading", "semi")),
        None,
    )
    clause = Node("collapsed_to")
    clause.attrs = {"id": link_id}
    node.insert_before(clause, semi, separator="\n  ")
    doc.insert_before(link, None, separator="\n")
    doc.insert_before(answer, None, separator="\n")
    _release_dependants(doc, node.attrs["id"], sign)
    if node.attrs.get("from_reading"):
        reading = doc.find_id(node.attrs["from_reading"])
        if reading is not None and reading.kind == "reading":
            reading.meta.provenance = dict(reading.meta.provenance or {})
            reading.meta.provenance["spent_as"] = answer_id
    result = {"link_id": link_id, "answer_id": answer_id, "embedding": emb}
    commit_operation(doc, store_key, fp, result)
    replay = _replay(doc, result)
    replay["replayed"] = False
    return replay


def _find_piq(doc, piq):
    node = doc.find_id(piq)
    if node is None or node.kind != "piq":
        raise CollapseError(f"no PIQ named {piq}")
    return node


def _replay(doc, result):
    return {
        "link": doc.find_id(result.get("link_id")),
        "answer": doc.find_id(result.get("answer_id")),
        "embedding": result.get("embedding"),
        "replayed": True,
    }


def _refuse_early(node, sign, magnitude, witness):
    if node.attrs.get("seems") != "viable":
        raise CollapseError("only a PIQ that SEEMS viable collapses")
    tag = (witness or {}).get("tag")
    if tag not in ("P", "A"):
        raise CollapseError("a PIQ never collapses on [R] or [AI] alone")
    if not (witness or {}).get("text"):
        raise CollapseError("the check witness needs verbatim text")
    if tag == "A" and not (witness or {}).get("source"):
        raise CollapseError("an [A] witness needs a source and verbatim text")
    if sign not in ("+", "-"):
        raise CollapseError("the resting phase after the quarter-turn is + or -")
    try:
        mag = float(magnitude)
    except (TypeError, ValueError):
        raise CollapseError("magnitude must be a number in [0, 1]") from None
    if mag < 0 or mag > 1:
        raise CollapseError("magnitude must be in [0, 1]")
    if not node.attrs.get("from_reading"):
        raise CollapseError("the quarter-turn collapses a viable reading; FROM READING is required")


def _release_dependants(doc, piq_id, sign):
    for node in doc.walk():
        if node.kind != "link" or node.attrs.get("given") != piq_id:
            continue
        if sign == "+":
            node.meta.held = False
            node.meta.voting_phase = node.attrs.get("sign")
        else:
            # A false premise withdraws support. It does not flip the written sign.
            node.meta.held = True
            node.meta.voting_phase = "?"


def _default_answer_id(piq_id):
    name = piq_id.split(":", 1)[-1]
    return "gg:" + name
