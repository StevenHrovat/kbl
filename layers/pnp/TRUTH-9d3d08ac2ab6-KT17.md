# Truth row 9d3d08ac2ab6 (KT17-TOP cut, piece 1 of 4): what the statement asks

Session: pnp/2026-12-27-1619 (council). Status: **[R]** hand derivation from the formal statement as shown by `og --hub pnp show 9d3d08ac2ab6` (statement author TheLarkInn, parent aa04cd1ca121, Truth subtree 14ec92de881b, 30p). Not Lean-checked; no take was made.

## Statement (shape only, quoted names)
∃ f K C, `ComputableInPolyTime id id f` ∧ (∀ n, 0 < K n) ∧ (∀ n > 0, (K n)^1000 ≤ C*n^198) ∧ for every n, adjacency bits a, vertex subset u of a loop-free symmetric **3-colourable** graph with every degree d satisfying n^599 ≤ d^1000: f outputs (D, w) with 0 < D, w i ≤ D, w supported in u, and
`u.card * D^2 ≤ K n * ∑ i, w i * (D - ∑ j, if i < j ∧ e i j then w j else 0)` (ℕ, truncated subtraction).

## Steps (each checkable by hand)
1. **Scale invariance.** Replacing (D, w) by (λD, λw), λ ≥ 1, multiplies both sides by λ² (truncated subtraction commutes with the factor λ). So only the shape p = w/D ∈ [0,1]^u matters.
2. **Independent sets are exact witnesses.** With w = D·1_I, I ⊆ u: the i-th term is D² when i has no later neighbour in I, else 0. "No i ∈ I has a later neighbour in I" is the same as "I is independent" (every edge has a smaller endpoint). So for independent I the right side is K n·|I|·D², and the inequality becomes |u| ≤ K n·|I|.
3. **Existence is free; only the poly-time map is hard.** G[u] is 3-colourable, so one colour class meets u in ≥ |u|/3 vertices, an independent I. With the constant K = 3 (C = 3^1000) the pointwise part holds for every input. What the row really asks is a poly-time f that *finds* an independent subset of u of size ≥ |u|/K(n), K(n) ≤ (C n^198)^(1/1000) ≈ n^0.198, in a 3-colourable graph whose min degree is ≥ n^0.599. Finding a 3-colouring is NP-hard, so step 3 gives no algorithm.
4. **Easy cases.** u = ∅: any D > 0, w = 0. |u| ≤ K n: one vertex of u with w = D = 1.
5. **Note on the degree hypothesis.** The min-degree bound is on the whole graph, not on G[u], so a Wigderson-style "colour a high-degree neighbourhood (it is bipartite)" step finds independent sets of size about deg/2 outside u, not necessarily inside u. Using it inside u is the open step.

## Open step (named, not assumed)
A poly-time procedure, proved in Lean against `PEqualNP.Library.ComputableInPolyTime`, that returns an independent subset of an arbitrary u of size ≥ |u|/K(n) under these hypotheses (the KT17 regime). No staged pre-solve; no take until a compiled, leancheck-clean file exists.

Created with AI assistance (pnp/2026-12-27-1619).
