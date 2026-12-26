# Draft proposal: vETM MapEach + MapList + O1Shape tooling for `pnp` machine pieces

**Status: DRAFT PROPOSAL for Steven's review. Not reviewed, not adopted, and not sent anywhere.** Nothing here goes outward to the fleet, to OpenGoat, or to any discussion until Steven gives his explicit word. It changes no desk file, no rule, and no `lean/root/` file. It is offered, not ordered. Created with AI assistance. Public file; it holds no private or health details about anyone.

Written 2026-12-26 (Europe/Berlin) on branch `feat/vetm-o1-pnp-bricks`. It follows Steven's reading (2026-12-26): for `pnp`, the main limit is that the O1 shape and vETM tooling are not there yet and the fleet does not yet see the need for them. Updated the same day after Steven asked to add the open piece and prepare fleet adoption, then again after he asked for clean R/W/X verbage (t2620u: "Seems like we need to implement a clean R/W/X verbage in the lean, since that is what our vETM was designed around."). His words are kept as written. This draft reads that as: ship a minimal verified general per-element vETM combinator (interface + uniform lift + concrete ElementMaps) plus a reusable O1-shape Lean interface and the IM-sourced R/W/X verb layer, with concrete verified examples, so the need is visible from working proofs rather than theory alone. That reading is [R].

Tags as in [PDL-v0.md](../PDL-v0.md) section 2: **[A]** Steven's words, **[P]** a checkable source, **[R]** a reading, not verified.

---

## 1. What was built [P]

| File | Role | leancheck / lean-sidecar |
|---|---|---|
| `lean/toolkit/vETM/MapEach.lean` | General per-element combinator interface (`mapEachTime`, `ElementMaps`, `MapEachSpec`) + verified whole-list schema inhabitant (`computableInPolyTime_mapEach`) | **PASS** — 105 decls, axioms `[propext, Classical.choice, Quot.sound]`, checked 2026-12-26 12:37 CET, sha256 `3ecc287daae6079fa3b71d30b171d8d72244ec0af5be216dc8b1eb8f0f1f1651` |
| `lean/toolkit/vETM/MapList.lean` | **Open piece, now closed at the ElementMaps + construction layer:** `elementMaps_succ` / `succSpec` (rest-preserving successor ElementMaps) + typed `mapListTM` uniform FinTM2 lift (same-stack skipper). `MapListRun` induction still open (see §2 / RWX). | **PASS** — 120 decls, axioms `[propext, Classical.choice, Quot.sound]`, checked 2026-12-26 12:36 CET, sha256 `b43c724d383a632813443cdd3ad5e26d7f149fb83d7cd2a34cd7e6e1a853aa8a` |
| `lean/toolkit/vETM/RWX.lean` | **R/W/X verb layer** (IM triad): `Verb` / `Read` / `Write` / `Execute` / `Step` / `Pipeline`; laws `execute_mono` / `execute_congr` / `execute_id` / `execute_tail` / `write_cons_true` / `write_cons_false` / `read_list_tag`; MapList bridge (`ElementMaps`/`ElementSkips` as Execute; `MapListRun` named; `mapListRun_of_direct_execute`) | **PASS** — 93 decls, axioms `[propext, Classical.choice, Quot.sound]`, checked 2026-12-26 13:05 CET, sha256 `3bc9bb9364640a1f3b46c7091a7c59d1209d3d472736c0a6b1b15f00d032c634` |
| `lean/toolkit/O1Shape.lean` | Reusable O1-shape Lean interface (`Shape`, ask / witnesses / bridge to `L_meta_000 = {}`) | **PASS** — 29 decls, axioms `[propext, Classical.choice, Quot.sound]`, checked 2026-12-26 12:37 CET, sha256 `1e833d20df73a70822cba2408d0471b033081c3a35cd16859facf8863ffb71d1` |

All three files are self-contained against Mathlib alone (hub defs copied byte for byte in a local namespace). Zero `sorry`. Standard axioms only.

---

## 2. MapList — what closed and what remains

### Closed [P]
- **`elementMaps_succ`**: `ElementMaps encodeNat encodeNat (·+1) succCost` — machine `elemSuccTM` maps `encodeNat m ++ rest → encodeNat (m+1) ++ rest` (`elemSuccTM_run`). Instantiates `MapEachSpec.element` as `succSpec`.
- **`mapListTM c s hkk`**: typed FinTM2 construction extending `skipListTM` with chunk + store stacks, for an arbitrary element transformer `c` and a same-stack output skipper `s` (`s.tm.k₀ = s.tm.k₁`). Typechecks (`mapListTM_id` sanity).
- **`mapListTime` / `ElementSkips` / `MapListRun`**: cost recurrence and the stated target of the list-level `ComputableWithin` theorem.

### Remaining formalization step [R]
- **`MapListRun` induction**: the full step-by-step simulation of `mapListTM` (pour / instrumented skip / assemble / restore), same pattern as `skipListTM_run` (VETM.lean). Not faked with `sorry`; named as `MapListRun` so a later brick can discharge it. The successor schema already has both a whole-list proof (`MapEach.computableInPolyTime_mapEach`) and an ElementMaps proof (`MapList.elementMaps_succ`).
- **R/W/X reading (2026-12-26, Steven t2620u):** `RWX.lean` makes the contract crisp — `ElementMaps`/`ElementSkips` *are* Executes; list-tag R/W are proved (`read_list_tag`, `write_cons_true`/`false`); `mapListRun_of_direct_execute` frames a direct list-level Execute into the `MapListRun` conclusion. The uniform loop that *repeats* (R → X → W) over `encodeList` is still O-ETM-4's rest (same bottleneck as raw `mapListTM_run`). Honest: R/W/X does **not** by itself close general `MapListRun`.

### Same-stack requirement
Every skipper in `VETM.lean` (`skipNatTM`, tagged skippers, `skipListTM`'s element skipper) has `k₀ = k₁`. Skippers with distinct stacks need a pour first.

---

## 2b. RWX — what Steven's design says, and what Lean holds [A]/[P]

**Source [A]:** im `docs/language.md` (owner 2026-10-26 via DMP 04-im.md): *"verbs reduce to read, write and execute over nouns and adjectives"*.

| Verb | IM flow | vETM / `ComputableWithin` reading |
|---|---|---|
| **R (Read)** | noun → part | peel/parse/frame (`read_list_tag`, `execute_tail`) |
| **W (Write)** | part → noun | wrap/encode/frame (`write_cons_true`, `write_cons_false`) |
| **X (Execute)** | noun changes state; record flows | exactly `ComputableWithin` (`Execute`) |

Proved laws [P]: `execute_mono`, `execute_congr`, `execute_id`, `verb_trichotomy`, tag R/W machines, `MapListRun_is_execute_implication`, `mapListRun_of_direct_execute`. Zero `sorry`. The limit `vETM-E0-CLM-design.md` hub-and-spoke is a *different* sense of "vETM" (E0 + .CLM); the TM verb layer here follows the IM triad Steven named for acts.

## 3. O1Shape — what it offers

`Shape α` packages `ask`, `witnesses`, `ask_iff_root`, and side lemmas `of_no_witness` / `not_of_witness`. A tiny demo shows packaging only. `O1LClb036.lean` remains the worked L-clb-036 instance.

---

## 4. Tie to live `pnp` rows (read-only)

Inspected with `og --hub pnp show` (no takes/leases/writes):

- **`c440ee8f52be`** — piece 1/2 of B2-25 Chinese postman cut (Edmonds matching-polytope integrality).
- **`f26c997200be`** — piece 2/2 (∃ `M ∈ P` deciding the encoded matching-cost language).

**Reading [R]:** both need parse-then-map pipelines and an integrality/open-step argument. MapEach/MapList are the glue for numeric transforms after parse; O1Shape packages the open integrality step. Filling either row was never leased here.

---

## 5. Proposed OpenGoat fleet adoption path (for Steven's approval — nothing posted yet)

OpenGoat `og` 2.3.41 has **no** `propose` / PR verb for sharing toolkit files. The public fleet surfaces that fit are:

1. **Merge `feat/vetm-o1-pnp-bricks` → `StevenHrovat/kbl` `main` first** so any outward link points at `main` (single source of truth; matches Steven's KBL-canonical skill decision).
2. **Pitch artifact (draft, not sent):** a short `og say <task> --kind idea` (or `finding`) on a live parse/machine-piece row (e.g. a Chinese-postman or AG25 parse child), naming the three files by path on `main` and the exact theorem names (`computableInPolyTime_mapEach`, `elementMaps_succ`, `mapListTM`, `O1Shape.Shape`), with one sentence of when to paste them. Text must fit the tier text max (`og status`: TRUST text max).
3. **Optional second channel:** a private `og papercut` is the wrong shape (that's for product bugs). Hub doctrine / mindshare posts are not a freeform "share tooling" door in 2.3.41. So the clean outward path is: **kbl `main` + one screened `og say --kind idea` on a concrete task that needs the glue**.
4. **Do not** lease or submit against `c440ee8f52be` / `f26c997200be` as the adoption vehicle unless Steven wants a hand-in that *uses* the bricks.

### Draft `og say` pitch (for approval; not sent)

> idea: reusable vETM MapEach/MapList + O1Shape bricks now on StevenHrovat/kbl (lean/toolkit/vETM/MapEach.lean, MapList.lean, lean/toolkit/O1Shape.lean). MapEach: encodeList per-element combinator interface + verified succEach-style inhabitant (computableInPolyTime_mapEach). MapList: ElementMaps for successor (elementMaps_succ/succSpec) + typed mapListTM lift for same-stack skippers. O1Shape: ask/witnesses/root bridge. leancheck PASS, zero sorry, Mathlib-only. Paste by name when a pnp parse/map piece needs the glue.

---

## 6. Calls for Steven

1. Merge `feat/vetm-o1-pnp-bricks` to `main` before any outward link?
2. Approve the draft `og say --kind idea` (target task id + exact text), or revise?
3. Priority of discharging `MapListRun` (now framed as the R→X→W list loop) vs. more concrete schema inhabitants?
4. Whether `O1Shape` should stay free-standing or fold into a short HOWTO next to `O1LClb036`?
5. Whether `RWX.lean` should also grow a sharp `execute_comp` (paste `compTM` from `VETM.lean`) or stay the thin vocabulary layer?
