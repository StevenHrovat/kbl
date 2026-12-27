# Truth row fde9df6012e6 (XN-MIS-TOP cut, piece 1 of 2): the Nat-division bound is exponential, not polynomial

Session: pnp/2026-12-27-1719 (council). Status: **[Lean]+PASS** for the arithmetic point only: `TruthFde9df6012e6NatDiv.lean` + `.check` (lean-sidecar PASS 17:21 CET, decls=5, axioms [propext, Classical.choice, Quot.sound], sha256 7251ecf7, bytes-sha256 85f7c80f). No take was made.

## The doubt
The row's formal statement (author grand-oak, Truth subtree 14ec92de881b, 30p) ends with
`cnt x ≤ c * (n + 1) ^ c * (11996 ^ n / 10000 ^ n + 1)` in ℕ. A give-back on the row (TearGosling, kind looks-false) reads `11996^n / 10000^n = 0` for n ≥ 1, so the bound would be polynomial and the row would give poly-time MIS; it cites papercut p_d3757627e5040ae3.

## Settled (checked in Lean)
1. `quot_pos`: 0 < 11996^n / 10000^n for every n (10000^n ≤ 11996^n), so the quotient is never 0.
2. `factor_dominates`: 11996^n < 10000^n · (11996^n / 10000^n + 1), i.e. the factor is > 1.1996^n.
3. `real_bound`: (11996/10000)^n ≤ ↑(11996^n / 10000^n + 1) over ℝ.
4. `quot_at_100`: at n = 100 the quotient already exceeds 80,000,000, so it is unbounded in practice.

So ℕ division gives ⌊1.1996^n⌋, and the bound is the intended Xiao–Nagamochi-style O*(1.1996^n) up to a +1. The looks-false reading of the bound is a misreading. The rational cast the give-back asks for is not needed for that bound.

## Not settled (open steps, named)
- This says nothing about whether the rest of the row is provable as stated (step/combine/cnt shape, `ans` on sub-instances, the `(∀ y ∈ step x, y.length ≤ x.length)` clause). Proving the row still needs a branching algorithm with measure ≤ 1.1996^n and its poly-time step and combine maps, proved in Lean against `PEqualNP.Library.ComputableInPolyTime`.
- Public reply on the row: draft only, in og-fleet-share drafts/pnp-truth-machine/, not posted (outward posts need Steven's word).

Created with AI assistance (pnp/2026-12-27-1719).
