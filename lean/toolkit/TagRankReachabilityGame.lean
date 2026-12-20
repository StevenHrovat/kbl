import Mathlib

/-!
# TagRankReachabilityGame (brick 2lo, pnp/2026-12-20-2116)

DMP / PDL frame:
- COUNT: finite vertex/tag space `Fin orderXc`, monotone tag-peeling hierarchy `R : ℕ → Fin orderXc → Prop`
  bounded by `orderXc` steps (cardinality of resolved tags increases strictly until stabilization),
  and minimal resolution tick `dXc i = Nat.find (hAll i)` per tag `i`.
- WHY-LINKS:
  1. (Forward: a winning policy + tag-rank `(fXc, dXc)` forbids any `trapXc sXc` because a tag `i ∈ sXc`
      of minimal `dXc i` has a stuck witness `x` whose forced/chosen successor tag stays in `sXc` with
      strictly smaller rank, contradicting minimality) — phase yes (1.0)
  2. (Backward: `R k` is monotone in `k`; on finite `Fin orderXc` the cardinality of `R k` stabilizes
      at some `K`, where `sXc := fun i => ¬ R K i` is a `trapXc` if nonempty; hence every tag enters
      `R K`, and `dXc i := Nat.find` with `Classical.choose` on controlled vertices yields `winsXc fXc dXc`)
      — phase yes (1.0)
- TICKS: `peel_mono` -> `exists_peel_fixpoint` -> `not_trap_implies_all_peeled` ->
  `tag_rank_reachability_iff_no_trap`.
- BREAK:
  - `self_loop_trap_break`: on `orderXc = 1` with a self-loop, no goals, and `tag = id`,
    `sXc = fun _ => True` is a `trapXc`, so no `(fXc, dXc)` can satisfy `winsXc`, confirming the
    no-trap hypothesis is tight.

Matches OpenGoat pnp 30p t0 L2 row 93a3e89a50ee (W21_L1_FLOW, parent 354a6f4a167a).
-/

namespace TagRankReachabilityGame

section Core

variable {orderXc : Nat}

/-- Monotone tag-peeling hierarchy: a tag `i` is peeled at stage `k + 1` iff every vertex with
tag `i` is either a goal, a controlled vertex with an edge into a stage-`k` tag, or a rival vertex
whose every outgoing edge lands in a stage-`k` tag. -/
def peel (edgeXc : Fin orderXc → Fin orderXc → Prop)
    (goalXc controlXc : Fin orderXc → Prop) (tagXc : Fin orderXc → Fin orderXc) :
    Nat → Fin orderXc → Prop
  | 0, _ => False
  | k + 1, i =>
      ∀ x : Fin orderXc, tagXc x = i →
        goalXc x ∨
        (controlXc x ∧ ∃ y, edgeXc x y ∧ peel edgeXc goalXc controlXc tagXc k (tagXc y)) ∨
        (¬ controlXc x ∧ ∀ y, edgeXc x y → peel edgeXc goalXc controlXc tagXc k (tagXc y))

lemma peel_mono (edgeXc : Fin orderXc → Fin orderXc → Prop)
    (goalXc controlXc : Fin orderXc → Prop) (tagXc : Fin orderXc → Fin orderXc) :
    ∀ k i, peel edgeXc goalXc controlXc tagXc k i → peel edgeXc goalXc controlXc tagXc (k + 1) i := by
  intro k
  induction k with
  | zero =>
      intro i h
      exact False.elim h
  | succ k ih =>
      intro i h x hx
      rcases h x hx with hg | ⟨hc, y, hed, hy⟩ | ⟨hr, hall⟩
      · exact Or.inl hg
      · exact Or.inr (Or.inl ⟨hc, y, hed, ih _ hy⟩)
      · exact Or.inr (Or.inr ⟨hr, fun y hed => ih _ (hall y hed)⟩)

lemma exists_peel_fixpoint (edgeXc : Fin orderXc → Fin orderXc → Prop)
    (goalXc controlXc : Fin orderXc → Prop) (tagXc : Fin orderXc → Fin orderXc) :
    ∃ K : Nat, ∀ i : Fin orderXc,
      peel edgeXc goalXc controlXc tagXc (K + 1) i → peel edgeXc goalXc controlXc tagXc K i := by
  classical
  let cnt : Nat → Nat := fun k =>
    (Finset.univ.filter fun i : Fin orderXc => peel edgeXc goalXc controlXc tagXc k i).card
  have hle : ∀ k, cnt k ≤ orderXc := fun k => by
    simpa [cnt] using (Finset.card_filter_le (s := (Finset.univ : Finset (Fin orderXc)))
      (p := fun i => peel edgeXc goalXc controlXc tagXc k i))
  by_contra hno
  push Not at hno
  have hstrict : ∀ k, cnt k + 1 ≤ cnt (k + 1) := by
    intro k
    rcases hno k with ⟨i, hi1, hi0⟩
    have hsub :
        (Finset.univ.filter fun j : Fin orderXc => peel edgeXc goalXc controlXc tagXc k j) ⊂
        (Finset.univ.filter fun j : Fin orderXc => peel edgeXc goalXc controlXc tagXc (k + 1) j) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact peel_mono edgeXc goalXc controlXc tagXc k j hj
      · intro heq
        have hmem : i ∈ Finset.univ.filter fun j : Fin orderXc =>
            peel edgeXc goalXc controlXc tagXc (k + 1) j := by
          simp [hi1]
        rw [← heq] at hmem
        simp [hi0] at hmem
    exact Finset.card_lt_card hsub
  have hgrow : ∀ k, k ≤ cnt k := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.le_trans (Nat.succ_le_succ ih) (hstrict k)
  have hbad : orderXc + 1 ≤ orderXc := Nat.le_trans (hgrow (orderXc + 1)) (hle (orderXc + 1))
  omega

/-- Main equivalence matching OpenGoat pnp row 93a3e89a50ee. -/
theorem tag_rank_reachability_iff_no_trap :
    ∀ orderXc : Nat,
      let VXc := Fin orderXc
      let SXc := VXc → Prop
      let EXc := VXc → SXc
      let FXc := VXc → VXc
      let DXc := VXc → Nat
      ∀ (edgeXc : EXc) (goalXc controlXc : SXc) (tagXc : FXc),
        let liveXc (sXc : SXc) := ∃ xXc, sXc xXc
        let rivalXc (xXc : VXc) := ¬ controlXc xXc
        let stuckXc (sXc : SXc) (xXc : VXc) := ¬ goalXc xXc ∧
          (controlXc xXc → ∀ yXc, edgeXc xXc yXc → sXc (tagXc yXc)) ∧
          (rivalXc xXc → ∃ yXc, edgeXc xXc yXc ∧ sXc (tagXc yXc))
        let trapXc (sXc : SXc) := liveXc sXc ∧ ∀ iXc, sXc iXc → ∃ xXc, tagXc xXc = iXc ∧ stuckXc sXc xXc
        let winsXc (fXc : FXc) (dXc : DXc) := ∀ xXc, ¬ goalXc xXc →
          (controlXc xXc → edgeXc xXc (fXc xXc) ∧ dXc (tagXc (fXc xXc)) < dXc (tagXc xXc)) ∧
          (rivalXc xXc → ∀ yXc, edgeXc xXc yXc → dXc (tagXc yXc) < dXc (tagXc xXc))
        (∃ fXc dXc, winsXc fXc dXc) ↔ ∀ sXc, ¬ trapXc sXc := by
  classical
  intro orderXc VXc SXc EXc FXc DXc edgeXc goalXc controlXc tagXc
  intro liveXc rivalXc stuckXc trapXc winsXc
  constructor
  · rintro ⟨fXc, dXc, hwin⟩ sXc ⟨⟨i0, hi0⟩, htrap⟩
    have hex : ∃ n : Nat, ∃ i : VXc, sXc i ∧ dXc i = n := ⟨dXc i0, i0, hi0, rfl⟩
    let m := Nat.find hex
    rcases Nat.find_spec hex with ⟨i, hi_s, hi_d⟩
    rcases htrap i hi_s with ⟨x, hx_tag, hng, hctrl_s, hriv_s⟩
    rcases hwin x hng with ⟨hctrl_w, hriv_w⟩
    by_cases hc : controlXc x
    · rcases hctrl_w hc with ⟨hed, hlt⟩
      have hmem : sXc (tagXc (fXc x)) := hctrl_s hc (fXc x) hed
      rw [hx_tag, hi_d] at hlt
      exact Nat.find_min hex hlt ⟨tagXc (fXc x), hmem, rfl⟩
    · rcases hriv_s hc with ⟨y, hed, hmem⟩
      have hlt : dXc (tagXc y) < dXc (tagXc x) := hriv_w hc y hed
      rw [hx_tag, hi_d] at hlt
      exact Nat.find_min hex hlt ⟨tagXc y, hmem, rfl⟩
  · intro hnotrap
    rcases exists_peel_fixpoint edgeXc goalXc controlXc tagXc with ⟨K, hfix⟩
    have hallK : ∀ i : VXc, peel edgeXc goalXc controlXc tagXc K i := by
      intro i0
      by_contra hni0
      let sXc : SXc := fun i => ¬ peel edgeXc goalXc controlXc tagXc K i
      apply hnotrap sXc
      refine ⟨⟨i0, hni0⟩, ?_⟩
      intro i hi
      have hni1 : ¬ peel edgeXc goalXc controlXc tagXc (K + 1) i := fun h1 => hi (hfix i h1)
      unfold peel at hni1
      push Not at hni1
      rcases hni1 with ⟨x, hx_tag, hng, hctrl_bad, hriv_bad⟩
      refine ⟨x, hx_tag, hng, ?_, ?_⟩
      · intro hc y hed
        exact hctrl_bad hc y hed
      · intro hr
        rcases hriv_bad hr with ⟨y, hed, hny⟩
        exact ⟨y, hed, hny⟩
    have hall : ∀ i : VXc, ∃ k : Nat, peel edgeXc goalXc controlXc tagXc k i :=
      fun i => ⟨K, hallK i⟩
    let dXc : DXc := fun i => Nat.find (hall i)
    have hd_pos : ∀ i : VXc, 0 < dXc i := by
      intro i
      have hspec : peel edgeXc goalXc controlXc tagXc (dXc i) i := Nat.find_spec (hall i)
      cases h0 : dXc i with
      | zero =>
          rw [h0] at hspec
          exact False.elim hspec
      | succ k => exact Nat.succ_pos k
    have hctrl_ex : ∀ x : VXc, ¬ goalXc x → controlXc x →
        ∃ y : VXc, edgeXc x y ∧ dXc (tagXc y) < dXc (tagXc x) := by
      intro x hng hc
      have hspec : peel edgeXc goalXc controlXc tagXc (dXc (tagXc x)) (tagXc x) := Nat.find_spec (hall (tagXc x))
      have hpos := hd_pos (tagXc x)
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos) with ⟨k, hk⟩
      rw [hk] at hspec
      rcases hspec x rfl with hg | ⟨_, y, hed, hy⟩ | ⟨hr, _⟩
      · exact False.elim (hng hg)
      · have hle : dXc (tagXc y) ≤ k := Nat.find_min' (hall (tagXc y)) hy
        exact ⟨y, hed, by omega⟩
      · exact False.elim (hr hc)
    let fXc : FXc := fun x =>
      if h : ¬ goalXc x ∧ controlXc x then Classical.choose (hctrl_ex x h.1 h.2) else x
    refine ⟨fXc, dXc, ?_⟩
    intro x hng
    have hspec : peel edgeXc goalXc controlXc tagXc (dXc (tagXc x)) (tagXc x) := Nat.find_spec (hall (tagXc x))
    have hpos := hd_pos (tagXc x)
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos) with ⟨k, hk⟩
    rw [hk] at hspec
    constructor
    · intro hc
      have hcond : ¬ goalXc x ∧ controlXc x := ⟨hng, hc⟩
      have hf : fXc x = Classical.choose (hctrl_ex x hng hc) := by simp [fXc, hcond]
      rw [hf]
      exact Classical.choose_spec (hctrl_ex x hng hc)
    · intro hr y hed
      rcases hspec x rfl with hg | ⟨hc, _⟩ | ⟨_, hall_y⟩
      · exact False.elim (hng hg)
      · exact False.elim (hr hc)
      · have hy : peel edgeXc goalXc controlXc tagXc k (tagXc y) := hall_y y hed
        have hle : dXc (tagXc y) ≤ k := Nat.find_min' (hall (tagXc y)) hy
        omega

/-- Break witness: a single-vertex self-loop with no goals and `tag = id` forms a trap,
confirming the no-trap hypothesis is essential. -/
lemma self_loop_trap_break :
    let edgeXc : Fin 1 → Fin 1 → Prop := fun _ _ => True
    let goalXc : Fin 1 → Prop := fun _ => False
    let controlXc : Fin 1 → Prop := fun _ => True
    let tagXc : Fin 1 → Fin 1 := id
    ¬ ∃ (fXc : Fin 1 → Fin 1) (dXc : Fin 1 → Nat),
      ∀ xXc, ¬ goalXc xXc →
        (controlXc xXc → edgeXc xXc (fXc xXc) ∧ dXc (tagXc (fXc xXc)) < dXc (tagXc xXc)) ∧
        (¬ controlXc xXc → ∀ yXc, edgeXc xXc yXc → dXc (tagXc yXc) < dXc (tagXc xXc)) := by
  intro edgeXc goalXc controlXc tagXc
  rintro ⟨fXc, dXc, hwin⟩
  have h0 := (hwin 0 (by simp [goalXc])).1 (by simp [controlXc])
  have hf : fXc 0 = 0 := Subsingleton.elim _ _
  have hlt : dXc 0 < dXc 0 := by simpa [tagXc, hf] using h0.2
  exact Nat.lt_irrefl _ hlt

end Core

end TagRankReachabilityGame
