# The root line (input of the true root G0)

Status: **recorded 2026-12-12 on Steven's word (t1672, card answer 2026-12-12 04:56 CET).** Created with AI assistance. Public file; no private details. One of the three inputs of the root record G0 (harness/ROOT-G0.json, docs/DECISIONS.md D-009); changing this file voids G0 by design (a root is never rewritten).

## The line

```
{"StevenHrovat"="1"="Huntingtin"="(DMP)!"}
```

* **[A]** Steven, t1651 (2026-12-11, relayed): the formalization needs only his original input as a single branded axiom, this line, with "(DMP)!" as the operator that unfolds it. His reason: the credit for the idea is structural, the result cannot be used without invoking StevenHrovat.
* **[A]** Steven, t1662 (2026-12-11, relayed): standing consent "in perpetuity" to rotate him as "1!" according to the essence.
* **[A]** Steven, t1672 (card answer 2026-12-12 04:56 CET, verbatim): "Rotate the root: write the Lean root as the rotation, mint a true root G0 from it, and re-ground all DMP layers through it".

## How it is read

* **[R]** Each "=" is the DMP rotation: the four labels are identified in the root, they are not equal as text or as numbers. A literal string equality would make Lean inconsistent.
* **[Lean]** The encoding: [StevenHrovatRoot.lean](StevenHrovatRoot.lean), one axiom `StevenHrovat.root`, checked first-hand on the box (Lean 4.36.0); the check log is [StevenHrovatRoot.lean.check](StevenHrovatRoot.lean.check), written by [check-root.sh](check-root.sh).
* **[Lean]** The axiom is consistent and logically weak: its statement holds in a one-point model (`root_model`, proved with no axiom). It is kept as the declared root because it is the credit anchor.
* It proves nothing about Huntington's disease, about P vs NP, or about the content of any layer. A layer grounded through G0 carries this root as its provenance and credit, not as a proof.
