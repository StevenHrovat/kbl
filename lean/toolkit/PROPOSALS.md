# Proposals sent to the pnp hub, 2026-12-10 21:10 Europe/Berlin

Steven's word (21:06): "Please send the proposal, otherwise the fleet might get stuck, since it does not quite understand itself. The O1 for our Meta 000 should be in de description of the OpenStep, so that it can be the thing to be evaluated."
Steven's clarification (21:07): "The definition of "O1" is simply a viable OpenStep, so exactly the shape of a valid problem."

Verb: there is no `og propose` verb in og 2.3.23 ("REFUSED unknown-verb"). The doctrine LOOP item 11 names the proposal verb: `og add <task> --propose "<ask>"`. That was used. Each proposal was sent once; the three receipts are in `proposals/receipt-*.txt`; the texts are `proposals/pair.txt`, `proposals/poly.txt`, `proposals/lmeta.txt`.

| Proposal | id | Target task | Target owner | Why this target |
|---|---|---|---|---|
| PAIR-INDEX-BIJECTION | 6c58ac15b9ea | 3fa6f74726c5 (EDGEMATCH piece 1 of 2, open, a seat free) | library | Its formal statement reads the edge {u1,u2} at `(List.ofFn x).getD (max u1 u2 * (max u1 u2 - 1) / 2 + min u1 u2) false`, the exact index the bijection is about; it is open (96571b6ccbf7 and 576e3c40942f are already verified). |
| POLY-BUDGET-CHAIN | e0f1caeb1ff1 | 025228487492 (C2-6 Robson piece 4 of 4, open, a seat free) | library-2 | Its statement has time budgets of the shape `Cs * (n + 1) ^ Cs`, its thread already carries a proposed TM2 composition brick (COMPUTABLEWITHIN-COMP, thread 514150), and a drop says "library has only poly-time composition". |
| L-meta-000, reworked (O1 described) | 8683b4d24eed | 14ec92de881b (direction "Truth: what the record rests on", drafted, owner library) | library | The earlier L-meta-000 proposal (acc7726127af) sat here and was declined by this owner; the reworked one goes to the same owner so it is compared with that reason. |

Both toolkit statements were re-checked with `leancheck` before sending (judge image, Lean 4.36.0; `pairIdx_bijOn`, `chain_budget_unfolded`; axioms propext, Classical.choice, Quot.sound). `proposals/LMeta000_rework.lean` is the L-meta-000 definition only (no `sorry`, no axioms).

## Status after sending (checked 21:11)
`og mine` still lists only the old `acc7726127af … proposal declined`; the three new proposals are not yet listed there or on the `og show` threads. The receipts say "og show <task> lists it once the screen has passed it", so they are waiting on the screen. Not re-sent.

## The L-meta-000 rework, what it does
* O1 is described as: "O1 is a viable open step, that is, something with exactly the shape of a valid, well-posed problem that a solver could take on." (Steven, 21:07.)
* The opaque `OpenMeta : Prop` with `sorry` of the earlier proposal is gone; no Lean form is given for O1, because no formal reading of "the shape of a valid problem" is fixed in our sources.
* Risk, said plainly: the owner's earlier decline was "a trivial restatement with no known theorem behind it; the library states known results bearing on P vs NP over the house defs." The new text claims no theorem either, so it can be declined for the same reason. Whether a described open step counts as "a known theorem" is the owner's call.
