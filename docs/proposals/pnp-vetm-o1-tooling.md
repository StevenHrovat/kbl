# Draft proposal: vETM MapEach + O1Shape tooling for `pnp` machine pieces

**Status: DRAFT PROPOSAL for Steven's review. Not reviewed, not adopted, and not sent anywhere.** Nothing here goes outward to the fleet, to OpenGoat, or to any discussion until Steven gives his explicit word. It changes no desk file, no rule, and no `lean/root/` file. It is offered, not ordered. Created with AI assistance. Public file; it holds no private or health details about anyone.

Written 2026-12-26 (Europe/Berlin) on branch `feat/vetm-o1-pnp-bricks`, from kbl `main` `d516539`. It follows Steven's reading (2026-12-26): for `pnp`, the main limit is that the O1 shape and vETM tooling are not there yet and the fleet does not yet see the need for them. His words are kept as written. This draft reads that as: ship a minimal verified general per-element vETM combinator interface plus a reusable O1-shape Lean interface, with concrete verified examples, so the need is visible from working proofs rather than theory alone. That reading is [R].

Tags as in [PDL-v0.md](../PDL-v0.md) section 2: **[A]** Steven's words, **[P]** a checkable source, **[R]** a reading, not verified.

---

## 1. What was built [P]

| File | Role | leancheck / lean-sidecar |
|---|---|---|
| `lean/toolkit/vETM/MapEach.lean` | General per-element combinator interface (`mapEachTime`, `ElementMaps`, `MapEachSpec`) + verified schema inhabitant (successor on each `ℕ` element of an `encodeList encodeNat` code) | **PASS** — 105 decls, axioms `[propext, Classical.choice, Quot.sound]`, checked 2026-12-26 12:18 CET, sha256 `3ecc287daae6079fa3b71d30b171d8d72244ec0af5be216dc8b1eb8f0f1f1651` |
| `lean/toolkit/O1Shape.lean` | Reusable O1-shape Lean interface (ask / witnesses / bridge to `L_meta_000 = {}`), modelled on `O1LClb036.lean` | **PASS** — 29 decls, axioms `[propext, Classical.choice, Quot.sound]`, checked 2026-12-26 12:16 CET, sha256 `1e833d20df73a70822cba2408d0471b033081c3a35cd16859facf8863ffb71d1` |

Both files are self-contained against Mathlib alone (hub defs copied byte for byte in a local namespace, same pattern as `SuccEach` / `RevEach`). Zero `sorry`. Standard axioms only.

---

## 2. MapEach — what it closes and what stays open

**Closes (Q-vetm-006 open rest, docs/HOWTO-VETM.md item 6):**
- Names the general combinator contract: if a machine maps `e a ++ rest → e' (f a) ++ rest` within `T`, the list-level cost is `mapEachTime` (costs add, plus a constant per element for the list tag and the hand-over) — same shape as `skipListTime` in `VETM.lean`.
- Ships a verified schema inhabitant: `computableInPolyTime_mapEach` (`l.map (· + 1)` on `encodeList encodeNat`, time `3 n`), with `mapTM_run`, `mapEach_moves`, and `mapEach_not_hom` (HomList cannot do it).

**Still open [R]:**
- The uniform FinTM2 lift of an *arbitrary* element `TM2ComputableAux` (extending `skipListTM` with an output stack / output-element skipper) that would discharge `MapEachSpec.element` for any `f`. `succCost` records the per-element budget; the `element` field itself is that open aux-lift.
- Parse-then-map pipelines that glue `UnconsNat` / `ParseList` into `MapEach` for concrete `pnp` edge-table transforms.

---

## 3. O1Shape — what it offers

`Shape α` packages:
- `ask : Prop` — stated as a `def`, not proved, not assumed;
- `witnesses : Set α` — the set whose emptiness is the ask;
- `ask_iff_root` — proved bridge to `L_meta_000 = {}`;
- side lemmas `of_no_witness` / `not_of_witness` / `not_ask_iff_nonempty`.

A tiny demo (`noEvenPrimeGtTwo`) shows packaging only; it does **not** prove the number-theoretic claim. `O1LClb036.lean` remains the worked L-clb-036 instance; this file only names the shape.

---

## 4. Tie to live `pnp` rows (read-only)

Inspected with `og --hub pnp show` (no takes/leases/writes):

- **`c440ee8f52be`** — piece 1 of 2 of a certified cut (depth 5) on B2-25 Chinese postman in P (Edmonds–Johnson 1973). Formal statement: Edmonds matching-polytope integrality (fractional feasible `x` of cost ≤ 2B iff integral matching of cost ≤ 2B). Seat open at inspection.
- **`f26c997200be`** — piece 2 of 2 of the same cut. Formal statement: ∃ `M ∈ P` deciding the encoded matching-cost language. Seat status as shown live.

**Reading [R]:** both pieces need (i) parse of an encoded edge table and (ii) an integrality/open-step argument. MapEach is the glue for (i)'s numeric transforms after parse; O1Shape is the natural packaging for (ii) ("every fractional counterexample is empty"). Filling either row is **not** done here and was never leased.

---

## 5. Calls for Steven

1. Keep / revise / drop the `MapEach` interface names (`mapEachTime`, `ElementMaps`, `MapEachSpec`)?
2. Priority of the open aux-lift (arbitrary element `TM2ComputableAux` → list machine) vs. more concrete schema inhabitants (e.g. double, reverse-bits)?
3. Whether `O1Shape` should stay a free-standing toolkit file or be folded into a short HOWTO next to `O1LClb036`?
4. Whether / where any of this should be shown to the fleet (nothing goes out from this draft).
