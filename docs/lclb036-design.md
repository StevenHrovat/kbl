# L-clb-036: three layers

The module is `lean/toolkit/LClb036.lean`. The hub statement is left as it stands. The vBox duality is a reading on top of it. The reflection-positivity half is parked.

**Layer A is the hub statement.** `L_clb_036` says there is no size function `s` and constant `c` such that `s n ^ 100 ≤ c * (n + 1) ^ 101` for every `n` and SAT is in `SIZE s`. The hub text is "SAT has no fan-in two circuits of size O(n^1.01)". That text is from the v1 export. The live v2 hash was not rechecked. The statement is not proved in this module.

**Layer B is the through-line reading.** For each constant `c`, the box `sizeBox c` has one tick per input length `n`. The claim at tick `n` is that SAT at length `n` has a fan-in-two circuit within the size bound for `c`. Proved: `L_clb_036` if and only if every such box fails to be DMP-complete (one failing tick refutes the box), and the negation if and only if some box is DMP-complete (a circuit family, one circuit per length).

**Layer C is parked.** Reflection positivity at the DB is recorded only as a reading in the module docstring. It is unsourced. It is not a theorem and not a PIQ. The module states no implication between that reading and `L_clb_036`.

`SAT` and `SIZE` are copied from `open-goat/pequalnp-proofs` at commit `4db4bf951404b36631eab8311508cfb712268273`, and the file says so. The copy matches those definitions. They are not imported: the SAT file's other import is the Res(lin) section, which this statement does not use. `Arsenal.Observable` and `Arsenal.Rotation.Box` are not imported either (they sit on a different Mathlib pin and pull the rest of that arsenal). The equivalences are proved directly, in the shape of that arsenal's "complete iff every tick" and "one failing tick refutes the box". The repo lake library stays the prelude-only `ODP` library; this file is not added to it.
