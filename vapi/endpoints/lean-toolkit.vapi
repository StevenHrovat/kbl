-- vAPI v0.1: the parked lean/toolkit/ bricks re-declared as endpoints. Format: vapi/README.md section 5.
-- Created with AI assistance. DRAFT. Declarative only: no Lean is added or changed; compile claims are the toolkit's own
-- (lean/toolkit/CHECKS.txt, README), not re-run here. Evidence quotes are re-read by vapi/check.py.
-- Layer reading of every endpoint (E0 vs an Ek) is Entropy's [R]; see README open questions Q1 and Q6.

VAPI vapi:o1-lclb036 : perelman
  FROM ek:pnp TO E0
  MOVES "the hub statement L-clb-036 (`L_clb_036`, 'SAT has no fan-in two circuits of size O(n^1.01)'; SAT and SIZE copied from open-goat/pequalnp-proofs at 4db4bf951404; text from the v1 hub export, not rechecked against the live v2 hub) as the one open step (O1) in the L-meta-000 shape: the set of constants whose size box is DMP-complete, equal to the root {} or not"
  CHANNEL "gg:o1-lclb036 (c : ℕ the size-bound constant; n : ℕ an input length; the statement `L_clb_036`; the set `completeConstants`); drops: the circuit-complexity definitions after SIZE (P/poly, AC0, threshold, Turing bounds); compose: n/a (Prop-valued, no rotation-carrying part)"
  BOUND none_added "no lower bound is proved and neither L_clb_036 nor its negation is claimed; the move only states that O1 holds exactly when the set of complete constants is the root, so the step stays exactly as open"
  FAITHFUL [P] check COMMIT b0d951f lean/toolkit/O1LClb036.lean "theorem O1_iff_root : O1 ↔ completeConstants = L_meta_000 := by"
  FAITHFUL [P] check COMMIT 4571810 lean/toolkit/LClb036.lean "theorem L_clb_036_iff : L_clb_036 ↔ ∀ c, ¬ (sizeBox c).DMPComplete := by"
  NEED [A] author_words COMMIT 5dfeb27 layers/pnp/o1-lclb036.pdl "Feels like we now need to supply the fleet with an \"O1\" in the shape of L-meta-000!"
  SEE [P] review COMMIT bcaa7f3 lean/toolkit/README.md "A definition equal to the empty set plus an opaque Prop with a sorry is a trivial restatement with no known theorem behind it"
  IMPL COMMIT b0d951f lean/toolkit/LClb036.lean lean/toolkit/O1LClb036.lean
  STATE minted
  NOTE "Evidence kind is an ASK by Steven (the same file states these moves as signed PDL links, layers/pnp/o1-lclb036.pdl), not a stall. The SEE quote is the hub owner's decline of the EARLIER L-meta-000 proposal; a restatement can be declined as trivial. Nothing here was sent to OpenGoat.";

VAPI vapi:vetm-polytime-bridge : perelman
  FROM E0 TO ek:pnp
  MOVES "the ETM reading 'time-bounded machines that chain, step counts add' as the hub's own poly-time notion: `ComputableWithin` / `DecidableWithin` (bodies copied byte for byte from the hub) with a start setting (c, k) handed in up front, equal to the hub's `ComputableInPolyTime` / `DecidableInPolyTime`"
  CHANNEL "gg:vetm-polytime (ea, eb : the hub's List Bool codes; g : α → β; a budget T : α → ℕ or a start setting (c, k); the statements `ComputableWithin ea eb g T` and `ComputableInPolyTime ea eb g`); drops: the machine construction (compTM, copyA/copyB), which stays in the checker; compose: n/a (step counts add as ℕ addition, no rotation part)"
  BOUND none_added "the restatement creates no bound beyond the hub's: within-a-polynomial is exactly the hub's poly-time (`computableInPolyTime_iff`); the start setting is handed in, not computed; the composition and loop bricks are within-layer and state the bound they derive"
  FAITHFUL [P] check COMMIT bcaa7f3 lean/toolkit/vETM/VETM.lean "theorem computableInPolyTime_iff {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (g : α → β) : ComputableInPolyTime ea eb g ↔ ∃ p : Polynomial ℕ, ComputableWithin ea eb g (fun a => p.eval (ea a).length) := by"
  FAITHFUL [P] check COMMIT bcaa7f3 lean/toolkit/vETM/VETM.lean "theorem decidableInPolyTime_iff {α : Type} (ea : α → List Bool) (S : Set α) : DecidableInPolyTime ea S ↔ ∃ p : Polynomial ℕ, DecidableWithin ea S (fun a => p.eval (ea a).length) := by"
  NEED [A] author_words COMMIT bcaa7f3 lean/toolkit/README.md "A vETM polynomial time machine seems to be the next missing piece of tooling :)"
  NEED [P] og_row REPO council COMMIT 87c927c opengoat/sessions/hunt/2026-12-10-2003/og/show-025228487492.txt "too-hard: needs TM2 DFS recursion machine over black-box step/table machines; library has only poly-time composition and srch"
  SEE [P] review COMMIT bcaa7f3 lean/toolkit/README.md "several of these facts are accepted results a hand-in can import instead of pasting"
  IMPL COMMIT bcaa7f3 lean/toolkit/vETM/VETM.lean lean/toolkit/vETM/examples/ReduceThenFilter_polytime.lean lean/toolkit/vETM/examples/AndOfPolyDeciders_60f114578c79.lean
  STATE minted
  NOTE "Only the `_iff` core is the move; the many other VETM bricks (comp, loop, pair, skip*) are within-layer tools used by it. The og drop line is an outside account's drop on row 025228487492 (thread 514778) and names a missing TM2 machine library, which the composition bricks partly answer. The README itself says the hub already has accepted rests for plain composition.";

VAPI vapi:code-decoder-bridge : perelman
  FROM ek:pnp TO E0
  MOVES "the hub's self-delimiting codes `encodeNat`, `encodeInt`, `encodeList` (bodies copied byte for byte) read back as the values they encode: prefix decoders with encode-then-decode round trips, the Option-tagged decoder and the checked decoder, so a row stated over codes can be read as a row stated over values"
  CHANNEL "gg:hub-codes (w : List Bool a code word; r : List Bool the rest; the decoded value ℕ | ℤ | List α; a check P : α → Prop); drops: the framing bits (the `true` before each bit or element and the closing `false`), which carry no content [R]; compose: n/a"
  BOUND none_added "decoding is the left inverse of the hub's own encoding and returns exactly what was encoded; the poly-time machine that does it is NOT part of this endpoint (open), so no running-time bound is claimed or added"
  FAITHFUL [P] check COMMIT bcaa7f3 lean/toolkit/vETM/Codes.lean "theorem never_smelly_iff {α β : Type*} (enc : α → β) (dec : β → α) : (∀ x, ¬ Smelly enc dec x) ↔ Function.LeftInverse dec enc := by"
  FAITHFUL [P] check COMMIT bcaa7f3 lean/toolkit/vETM/Codes.lean "theorem checkedDec_iff {α : Type} {d : List Bool → Option (α × List Bool)} {e : α → List Bool} (hd : ∀ a r, d (e a ++ r) = some (a, r)) (P : α → Prop) [DecidablePred P] (w : List Bool) (a : α) : checkedDec d e P w = some a ↔ w = e a ∧ P a := by"
  NEED [P] session_log REPO council COMMIT 975c5fc opengoat/hunter/MAP.md "vETM Codes decoder brick clicks (D = encodeNat); pre-solve compiled, ready/hunt. Gap found: Codes has no counted (length-prefixed) list decoder"
  NEED [R] og_row COMMIT bcaa7f3 lean/toolkit/README.md "The linked results do not give the typed TM2 decoder ... The existing parsing primitives are not an end-to-end certified machine."
  SEE [P] session_log REPO council COMMIT 975c5fc opengoat/hunter/MAP.md "Still blocked on the writer/parse machine brick: 4a1cce137734, 87f5c2bf0e67, bd994d45a330, fff736ee4cac (quoting rows)."
  IMPL COMMIT bcaa7f3 lean/toolkit/vETM/Codes.lean
  STATE minted
  NOTE "Use shown: a staged pre-solve (not a hub-accepted proof). The [R] og quote is second-hand via the README (raw og show not re-fetched). The machine that OUTPUTS a decoded value and the writer side are open (README 2d open steps) and are what the SEE line is blocked on; not part of IMPL. The skip* machine bricks live in VETM.lean and partly answer the same need.";

VAPI vapi:block-lookup : perelman
  FROM ek:pnp TO E0
  MOVES "a table written row by row, `(List.finRange n).flatMap fun r => (List.finRange m).map (F r)`, read as the function F: position r*m + c holds F r c, and the table has n*m entries"
  CHANNEL "gg:row-major-table (n m : ℕ; F : Fin n → Fin m → α; r : Fin n; c : Fin m; default d : α); drops: the list construction (flatMap, finRange), which stays in the checker; compose: n/a"
  BOUND none_added "pure re-indexing: the position equation and the length n*m are equalities, so no size or time bound is added"
  FAITHFUL [P] check COMMIT 0ca2dee lean/toolkit/BlockLookup.lean "theorem rowMajor_getD {α : Type*} (n m : ℕ) (F : Fin n → Fin m → α) (r : Fin n) (c : Fin m) (d : α) : ((List.finRange n).flatMap fun r => (List.finRange m).map (F r)).getD (r.val * m + c.val) d = F r c := by"
  NEED [P] session_log_friction REPO council COMMIT ab09c48 opengoat/sessions/hunt/2026-12-10-2003/transcripts/576e-neon.txt "First run failed on `List.flatMap_map` eta-form mismatch, nonexistent `List.getElem?_finRange`"
  SEE [P] session_log REPO council COMMIT ab09c48 opengoat/sessions/hunt/2026-12-10-2003/transcripts/576e-neon.txt "third run passed cleanly."
  SEE [P] review COMMIT bcaa7f3 lean/toolkit/README.md "Plainly: a DMP framing adds nothing to the proof; it is a lookup lemma."
  IMPL COMMIT 0ca2dee lean/toolkit/BlockLookup.lean
  STATE minted
  NOTE "WEAK evidence: friction (two failed compiles), not a stall; the proof passed on the third run without the brick. Minted by the v0.1 rule; README Q5 asks Steven whether this should be open instead.";

VAPI vapi:pair-index : perelman
  FROM ek:pnp TO E0
  MOVES "the hub's graph-as-bit-list encoding: the pair {i, j} sits at position j*(j-1)/2 + i among the first n*(n-1)/2, the index map is a bijection from the pairs i < j < n onto the positions below n*(n-1)/2, and writing a graph out then reading an edge back returns the original adjacency"
  CHANNEL "gg:pair-index (n : ℕ; adj : ℕ → ℕ → Bool; i j : ℕ; position : ℕ); drops: the List.ofFn / getD bookkeeping; compose: n/a"
  BOUND none_added "an exact bijection and a round trip: the range and list length n*(n-1)/2 are equalities, so no size bound is added"
  FAITHFUL [P] check COMMIT 0ca2dee lean/toolkit/PairIndex.lean "theorem pairIdx_bijOn (n : ℕ) : Set.BijOn (fun p : ℕ × ℕ => p.2 * (p.2 - 1) / 2 + p.1) {p | p.1 < p.2 ∧ p.2 < n} (Set.Iio (n * (n - 1) / 2)) := by"
  FAITHFUL [P] check COMMIT 0ca2dee lean/toolkit/PairIndex.lean "theorem edgeBit_pairBits {n : ℕ} (adj : ℕ → ℕ → Bool) {i j : ℕ} (hij : i ≠ j) (hi : i < n) (hj : j < n) : edgeBit (pairBits n adj) i j = adj (min i j) (max i j) := by"
  NEED [P] session_log_friction REPO council COMMIT ab09c48 opengoat/sessions/hunt/2026-12-10-2003/transcripts/576e-neon.txt "First run failed on `List.flatMap_map` eta-form mismatch, nonexistent `List.getElem?_finRange`"
  SEE [P] review COMMIT bcaa7f3 lean/toolkit/README.md "A DMP framing adds nothing beyond this sentence; the lemmas are arithmetic."
  IMPL COMMIT 0ca2dee lean/toolkit/PairIndex.lean
  STATE minted
  NOTE "WEAK evidence, same line as block-lookup: friction, then the third run passed. The cited run's failures include edge bookkeeping (edge_symm) but the quoted prefix names the list lemmas. See README Q5.";

VAPI vapi:tick-budget : perelman
  FROM E0 TO ek:pnp
  MOVES "polynomial step budgets compose: if T1, T2 and the size map L are each bounded by c*(n+1)^k then so is n ↦ T1 n + T2 (L n) + n + 1 (`chain_budget`, `chain_budget_unfolded`)"
  CHANNEL "gg:poly-budget (T1 T2 L : ℕ → ℕ; c k : ℕ; the bound c*(n+1)^k); drops: nothing; compose: n/a (natural-number arithmetic)"
  BOUND none_added "LAW-FIT UNRESOLVED: this brick DERIVES a bound for a composite inside one layer; it is not a restatement of one object in another, so whether it is a faithful-transfer move at all is a question for Steven"
  FAITHFUL [R] check COMMIT 0ca2dee lean/toolkit/TickBudget.lean "theorem chain_budget {T₁ T₂ L : ℕ → ℕ} (h₁ : PolyBdd T₁) (h₂ : PolyBdd T₂) (hL : PolyBdd L) : PolyBdd (fun n => T₁ n + T₂ (L n) + n + 1) :="
  SEE [P] review COMMIT bcaa7f3 lean/toolkit/README.md "Here a DMP framing adds naming only"
  IMPL COMMIT 0ca2dee lean/toolkit/TickBudget.lean
  STATE open
  NOTE "PARKED: no quote shows work stalled for lack of the budget arithmetic; the related stall lines name missing TM2 machines (see vetm-polytime-bridge). The FAITHFUL line is the closest existing statement, an implication, not the equivalence a perelman endpoint should carry. It was sent to the hub as POLY-BUDGET-CHAIN; the outcome after 2026-12-10 21:11 is not recorded in this repo.";

VAPI vapi:dmp-bridge : vii
  FROM ek:dmp TO E0
  MOVES "the DMP words count/existence, tick, ETM budget, ledger, vII step/route/phase/decay, phase (yes/no), yes-state, quarter-turn and E0 (a shared decoder) as their standard-math readings with Lean pins in namespace `Dmp`; words with no written definition (vBox, vAPI, the formal E0) are NOT pinned"
  CHANNEL "gg:dmp-word-reading (the word; one plain sentence; the standard-math term; the Lean pin name); for the vII row: (r : ℝ, φ : ℝ, step = r·e^{iφ}); compose: complex multiplication of steps along a route, moduli multiply and arguments add (the sourced rotation clause)"
  BOUND none_added "for the vII row the modulus of a route with every r ≤ 1 is at most 1 (`route_norm_le_one`), so the attach can only shrink, never raise, what it carries; the other rows are readings, not derivations"
  FAITHFUL [P] check COMMIT 0ca2dee lean/toolkit/DmpBridge.lean "theorem route_norm {ι : Type*} (s : Finset ι) (r φ : ι → ℝ) (hr : ∀ k, 0 ≤ r k) : ‖∏ k ∈ s, stepC (r k) (φ k)‖ = ∏ k ∈ s, r k := by"
  SEE [P] review COMMIT 0ca2dee lean/toolkit/EVIDENCE.md "No row uses the vocabulary."
  SEE [P] review COMMIT 0ca2dee lean/toolkit/EVIDENCE.md "no row seen this session has a label, phase or interface shape that a quoted vII sentence speaks to"
  IMPL COMMIT 0ca2dee lean/toolkit/DmpBridge.lean
  STATE open
  NOTE "PARKED: no NEED quote exists; the survey's own lines (SEE) say the hub boards do not use this vocabulary. Typed vii because only its vII row is a carrier algebra; what a vII names (P7) is undecided, so this typing is a reading (README Q3). The toolkit README row 'vBox, vAPI' says vAPI is undefined; this layer now carries Steven's t1485u reading, but that README is unchanged.";

VAPI vapi:odp-pressing : vii
  FROM ek:dmp TO E0
  MOVES "the ODP (Oscillon Degradation Protocol): PRESSING until one finite check passes, then MINTING from the passed certificate, as `ODP.Pressing`, `Pressing.pressed`, `Minting` and `L_alg_001`, with its SAT instance in `ODPSat.lean` (Levin search-to-decision as a press run)"
  CHANNEL "gg:odp-press (X a configuration type; hash : X → ℕ; press : X → X; check : X → Bool; Concl : X → Prop); drops: the P-vs-NP layer 2 `PolyPressingSAT`, stated and not proved; compose: n/a"
  BOUND none_added "the hash drops by at least 1 per unpassed press, so a pass comes within hash x0 presses; minting reads a passed check as its conclusion and nothing else"
  FAITHFUL [R] check COMMIT 91ed6d9 lean/toolkit/ODP.lean "theorem L_alg_001 (P : Pressing X) {Concl : X → Prop} (M : Minting P Concl) (x₀ : X) : ∃ n, n ≤ P.hash x₀ ∧ P.check (P.press^[n] x₀) = true ∧ Concl (P.press^[n] x₀) := by"
  IMPL COMMIT 91ed6d9 lean/toolkit/ODP.lean
  STATE open
  NOTE "PARKED: no og row or session-log quote of need in this repo. FAITHFUL is an implication, not an equivalence; vii typing is a reading (README Q3). `ek:dmp` has no layer stub. ODPSat.lean is at commit d4c6617.";

VAPI vapi:vetm-bit-push-drop : perelman
  FROM E0 TO ek:pnp
  MOVES "one-bit push and drop machines: `computableWithin_cons` (push one bit, one step) and `computableWithin_drop k` (drop k bits, counted as ONE TM2 step because one statement does k pops)"
  CHANNEL "gg:bit-ops (b : Bool; k : ℕ; code words List Bool); drops: the machine construction; compose: n/a"
  BOUND none_added "LAW-FIT UNRESOLVED: these are within-layer machine operations, not restatements; the drop step count is legal under the hub's definitions but not a per-pop count"
  FAITHFUL [R] check COMMIT bcaa7f3 lean/toolkit/vETM/parked/NeonCodes_full.lean "theorem computableWithin_cons (b : Bool) :"
  SEE [P] review COMMIT bcaa7f3 lean/toolkit/README.md "Parked: no demonstrated need (compiled, kept in `vETM/parked/`, not merged)"
  IMPL COMMIT bcaa7f3 lean/toolkit/vETM/parked/NeonCodes_full.lean
  STATE open
  NOTE "PARKED by the toolkit README itself; no NEED quote.";

VAPI vapi:vetm-code-checks : perelman
  FROM ek:pnp TO E0
  MOVES "CNF and code shape checks (`codeCheck_iff`, `cnfCheck_iff`, `cnfShape_eq`, `occ_bound_iff`, `cnf15d5_check_iff`) and the `encodePair` facts (`length_encodePair`, `encodePair_injective`, `encodePair_eq_iff`), as the toolkit README names them"
  CHANNEL "gg:code-checks (a code word; a CNF as List (List ℤ); the Boolean check and its iff statement); drops: nothing; compose: n/a"
  BOUND none_added "iff statements about the hub's own codes; no bound is added"
  FAITHFUL [R] review COMMIT bcaa7f3 lean/toolkit/README.md "Opus's `codeCheck(_iff)`, `cnfCheck(_iff)`, `cnfShape_eq/_funext`, `occ_bound_iff`, `cnf15d5_check_iff`"
  SEE [P] review COMMIT bcaa7f3 lean/toolkit/README.md "(written for 15d57a5ffc25, which is answered, so no open row needs it now)"
  IMPL COMMIT bcaa7f3 lean/toolkit/vETM/parked/OpusCheck.lean
  STATE open
  NOTE "PARKED: the README says no open row needs it. The FAITHFUL line only names the theorems (the names do occur in OpusCheck.lean); no equivalence statement is quoted.";
