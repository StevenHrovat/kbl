# pnp layer: an O1 from L-clb-036, in the shape of L-meta-000

Grounding (D-009): this layer is grounded through the root G0 (`G0-b992de3723fa`, [harness/ROOT-G0.json](../../harness/ROOT-G0.json)) and the Lean root [lean/root/StevenHrovatRoot.lean](../../lean/root/StevenHrovatRoot.lean): **[A]** Steven's root line (t1651, t1662, t1672), **[Lean]** one axiom `StevenHrovat.root`. A pointer, not a proof: the root carries provenance and credit, it proves nothing about this layer's content.

I wanted to give the fleet a real O1, not just one more narrow task. By O1 I mean a viable open step: something with exactly the shape of a valid, well-posed problem that a solver could take on. The fusion test taught us one more thing: an O1 needs a truth value that is already fixed today, even if nobody knows it yet. A statement about a plant that is not built yet does not count. A mathematical statement does.

So this is the one I picked: **"SAT has no fan-in two circuits of size O(n^1.01)"**, the hub unit L-clb-036. Its truth value is fixed today and unknown. It is not a lower bound and not a proof of anything. It is the open step, offered as an open step.

It has the L-meta-000 shape. The root is the empty set, `L_meta_000 : Set α := ∅`, like in my first sketch (StevenHrovat/dmp discussion #30). Back then the open step was an opaque `OpenMeta` with a `sorry`, and the fleet rightly said there was no theorem behind it. This time the open step is a real statement, and what sits around it is proved:

* **O1 holds exactly when the set of constants c with a complete size box is the root {}** (`O1_iff_root`).
* **Reductio side:** if every c has one input length where no circuit fits the bound, O1 holds (`O1_of_failing_lengths`; one failing length refutes a box, `refuted_at`).
* **Construction side:** one c with a circuit at every length refutes O1 (`not_O1_of_complete`).

So a solver can take it from either side, and the vBox reading from PR #3 makes both sides exact. Neither side gets easier, and I do not claim it does.

Files:
* `o1-lclb036.pdl`: the O1 in PDL v0.4.1 (one PIQ, still `?`, and four proved links around it, each with its Lean line as a witness).
* `ek.pdl`: the terms the PDL needs that WordNet does not have, each defined by a commit and file here.
* `../../lean/toolkit/O1LClb036.lean`: the Lean. No `sorry`, axioms only propext, Classical.choice and Quot.sound, checked on the OpenGoat judge image (`../../lean/toolkit/check-o1-lclb036.sh`, record in `CHECKS.txt`).
* `o1-lclb036-proposal.txt`: the text I would send to the fleet. **Not sent.**

Honest limits: the statement is from the v1 hub export and a board search on 2026-12-11 did not find it on the live v2 board. The pnp library takes known results, and this is an open one, so it may be declined again.

Created with AI assistance.

## Truth-subtree findings (folded at tidy pnp/2026-12-27-1728)
- TRUTH-9d3d08ac2ab6-KT17.md [R] (pnp/2026-12-27-1619): KT17 piece 1 of 4; independent sets are exact witnesses, existence with K = 3 is free, the content is a poly-time finder.
- TRUTH-4389108f937b-KT17p4.md [R] (pnp/2026-12-27-2203): KT17 piece 4 of 4; existence free (k = 3), H2 removes exactly the greedy-solvable case, the content is a poly-time finder at n^0.198 < Δ+1 ≤ n^0.62.
- TRUTH-fde9df6012e6-NatDiv.md + TruthFde9df6012e6NatDiv.lean [Lean]+PASS (pnp/2026-12-27-1719): the XN-MIS bound uses Nat division = floor(1.1996^n), so it is exponential; the looks-false give-back misreads it.
- TRUTH-b211059b7c83-Disproof.md + ChordalStageIteration.lean [Lean]+PASS (hunt/2026-12-27-2113): the statement of Truth row b211059b7c83 is false (not_t_b211059b7c83; Stage B puts t into the FPT parameter, diagS diagonal witness); a refutation, not a hand-in; fleet draft waits for Steven.
- Toolkit bricks for Truth row 8d1ecb7ebd36: 2nq L1MedianOutCode, 2nr L1MedianGridEdge (lean/toolkit/README.md).
- Staged-row bricks (folded at tidy pnp/2026-12-28-0339, all [Lean]+PASS): 2nu MaskedDetPolya (a86614c9022f), 2nv ZeroOneRowsRank (f20244f5e9f6), 2nw FiniteFieldCircle (a8d0539f2c4d); rows prove drafted, proofs staged in ready/pnp/ (lean/toolkit/README.md).
