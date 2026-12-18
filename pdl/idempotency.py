"""Idempotency keys and fingerprint deduplication for PDL mutations.

Replaying a collapse, a state transition, or a keyed `add_record` returns
the record that was created the first time. The same key with a different
body is a conflict. The ledger lives on document `meta` and does not
enter the surface text. Created with AI assistance.
"""

from __future__ import annotations

import hashlib
import json

from pdl.problem import Problem, problem_type


def fingerprint(payload):
    raw = json.dumps(_freeze(payload), sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    return hashlib.sha256(raw.encode("utf-8")).hexdigest()


def begin_operation(doc, key, fp):
    """Return `(store_key, prior_or_None)`. Raises 409 when the key was used for another body."""
    ledger = _ledger(doc)
    store_key = key if key else "fp:" + fp
    prior = ledger.get(store_key)
    if prior is None and key:
        # A retry that omits the key still hits the fingerprint slot.
        prior = ledger.get("fp:" + fp)
        if prior is not None:
            return store_key, prior
    if prior is None:
        return store_key, None
    if prior["fingerprint"] != fp:
        raise Problem(
            type=problem_type("idempotency-conflict"),
            title="Idempotency conflict",
            status=409,
            detail=f"idempotency key {store_key!r} was already used for a different operation",
            instance=str(store_key),
        )
    return store_key, prior


def commit_operation(doc, key, fp, result):
    ledger = _ledger(doc)
    record = {"fingerprint": fp, "result": result}
    ledger[key] = record
    ledger["fp:" + fp] = record
    return record


def _ledger(doc):
    if doc.meta.idempotency is None:
        doc.meta.idempotency = {}
    return doc.meta.idempotency


def _freeze(value):
    if isinstance(value, dict):
        return {str(k): _freeze(value[k]) for k in value}
    if isinstance(value, (list, tuple)):
        return [_freeze(v) for v in value]
    if isinstance(value, (str, int, float, bool)) or value is None:
        return value
    return str(value)
