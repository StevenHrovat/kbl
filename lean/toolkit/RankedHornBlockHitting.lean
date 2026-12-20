import Mathlib

/-!
# RankedHornBlockHitting (brick 2lr, pnp/2026-12-20-2353)

DMP / PDL frame:
- COUNT: rank index `i ≤ n` in `ℕ`; closed prefix `x k := k < i` isolates the first unhit block `i`;
  strong induction on `i` propagates truth from `0` up to `n`; back-edge clauses `d` have `∃ j, b d j ∧ h d ≤ j`,
  which is disjoint from first-firing witnesses (`∀ j, b c j → j + 1 ≤ h c`).
- WHY-LINKS:
  1. (`ranked_horn_block_hitting`, necessity `→`: if some `i ≤ n` has no selected first-firing clause with `h c = i`,
      the prefix `x k := k < i` is closed under every selected clause via the ranking hypothesis, so `x n` yields
      `n < i`, contradicting `i ≤ n`) — phase yes (1.0)
  2. (`ranked_horn_block_hitting`, sufficiency `←`: given a hitting clause at each rank `i ≤ n`, strong induction
      on `i` proves `x i` for every closed `x : ℕ → Prop`, yielding `x n`) — phase yes (1.0)
  3. (`horn_back_edge_deletion`: any back-edge clause `d` with `∃ j, b d j ∧ h d ≤ j` cannot equal any
      first-firing witness `c` at rank `i` where `h c = i` and `∀ j, b c j → j + 1 ≤ i`, so deleting `d`
      preserves all block hits) — phase yes (1.0)
- TICKS: `Nat.strongRecOn`, `Classical.byContradiction` on prefix `(· < i)`, witness inequality contradiction.
- BREAK:
  - `ranked_horn_needs_rank_condition`: at `n = 1` with one clause `h () = 1` and empty body, `x 1` is
    semantically forced while rank `0` has no hitting clause (showing the ranking hypothesis is tight).
  - `back_edge_deletion_needs_back_edge`: at `n = 0` with one unit clause `h () = 0` and empty body,
    deleting that clause breaks the rank-`0` hit (showing the back-edge hypothesis is tight).

Matches OpenGoat pnp L2 t0 A19 Horn median rows `f541d789704b` (48p, parent `ad64374f182c`)
and `dcccb0d1bbfa` (30p, parent `ad64374f182c`). Mathlib only; no hub imports.
-/

theorem ranked_horn_block_hitting :
    ∀ (C : Type) (h : C → ℕ) (b : C → ℕ → Prop) (s : C → Prop) , ∀ n : ℕ,
      (∀ c, s c → ∀ i, i + 1 ≤ h c → ∃ j, b c j ∧ i ≤ j) →
      ((∀ x : ℕ → Prop, (∀ c, s c → (∀ j, b c j → x j) → x (h c)) → x n) ↔
       (∀ i, i ≤ n → ∃ c, s c ∧ h c = i ∧ ∀ j, b c j → j + 1 ≤ i)) := by
  intro C h b s n hrank
  constructor
  · intro hsem i hi
    by_contra hno
    have hclosed : ∀ c, s c → (∀ j, b c j → j < i) → h c < i := by
      intro c hsc hbody
      rcases lt_trichotomy (h c) i with hlt | heq | hgt
      · exact hlt
      · exfalso
        apply hno
        exact ⟨c, hsc, heq, fun j hbj => hbody j hbj⟩
      · exfalso
        obtain ⟨j, hbj, hij⟩ := hrank c hsc i hgt
        exact absurd (hbody j hbj) (Nat.not_lt.mpr hij)
    have hxn : n < i := hsem (fun k => k < i) hclosed
    exact Nat.not_lt.mpr hi hxn
  · intro hhit x hclosed
    have hstep : ∀ i, i ≤ n → x i := by
      intro i
      induction i using Nat.strongRecOn with
      | ind i ih =>
        intro hi
        obtain ⟨c, hsc, hci, hbody⟩ := hhit i hi
        rw [← hci]
        exact hclosed c hsc (fun j hbj => ih j (hbody j hbj) (le_trans (Nat.le_of_succ_le (hbody j hbj)) hi))
    exact hstep n (le_refl n)

theorem horn_back_edge_deletion :
    ∀ (C : Type) (h : C → ℕ) (b : C → ℕ → Prop) (s : C → Prop) , ∀ n : ℕ,
      (∀ i, i ≤ n → ∃ c, s c ∧ h c = i ∧ ∀ j, b c j → j + 1 ≤ i) →
      ∀ d, s d → (∃ j, b d j ∧ h d ≤ j) →
      (∀ i, i ≤ n → ∃ c, (s c ∧ c ≠ d) ∧ h c = i ∧ ∀ j, b c j → j + 1 ≤ i) := by
  intro C h b s n hhit d _hsd ⟨jd, hbjd, hhdj⟩ i hi
  obtain ⟨c, hsc, hci, hbody⟩ := hhit i hi
  refine ⟨c, ⟨hsc, ?_⟩, hci, hbody⟩
  intro hcd
  subst hcd
  have hlt := hbody jd hbjd
  rw [hci] at hhdj
  exact Nat.not_lt.mpr hhdj hlt

/-- Break test: without the ranking hypothesis, a single clause `h () = 1` with empty body
semantically forces `x 1` even though rank `0` has no hitting clause. -/
theorem ranked_horn_needs_rank_condition :
    (∀ x : ℕ → Prop, (∀ _c : Unit, True → (∀ _j : ℕ, False → x _j) → x 1) → x 1) ∧
    ¬ (∀ i, i ≤ 1 → ∃ _c : Unit, True ∧ (1 : ℕ) = i ∧ ∀ _j : ℕ, False → _j + 1 ≤ i) := by
  constructor
  · intro x hclosed
    exact hclosed () trivial (fun _ hf => False.elim hf)
  · intro hhit
    obtain ⟨_, _, h10, _⟩ := hhit 0 (Nat.zero_le 1)
    exact Nat.one_ne_zero h10

/-- Break test: deleting a first-firing unit clause at rank `0` (not a back edge) breaks the hit. -/
theorem back_edge_deletion_needs_back_edge :
    ¬ (∀ i, i ≤ 0 → ∃ c : Unit, (True ∧ c ≠ ()) ∧ (0 : ℕ) = i ∧ ∀ _j : ℕ, False → _j + 1 ≤ i) := by
  intro h
  obtain ⟨c, ⟨_, hne⟩, _, _⟩ := h 0 (le_refl 0)
  exact hne (Subsingleton.elim c ())
