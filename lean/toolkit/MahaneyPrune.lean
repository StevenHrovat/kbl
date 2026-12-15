import Mathlib

/-! MahaneyPrune: the combinatorial core of Mahaney's pruning step (1982), over Mathlib only.
Council pnp/2026-12-15-0128, run-0126-1215, Celestia executor, no worker ask. Created with AI assistance.

Need [R]: pnp question row 06b6b48e0e24 (og show 01:3x CET 2026-12-15, `question open L4 300p`, owner lead-equal), ask:
"thin an ascending list to one survivor per image class (the latest); the top element satisfying a down-closed predicate
equal to membership of its image in a finite set lies within the first card-many survivors"; its proposal text
MAHANEY-PRUNE-CORE gives the Lean statement used verbatim in `mahaney_prune_core` below. The lead's thread line 1310621
asks: "Does the proof still cover a nondecreasing list with tied greatest elements, provided we ask only that a greatest
value survives?" and line 1310614 asks to "distinguish the hypotheses needed only on the input list from those on the
ambient order". `prune_top_le` answers both in Lean: nondecreasing (`Pairwise (· ≤ ·)`) suffices, and every hypothesis is
needed only on the list's own elements. Nothing is sent to the hub (a question is answered only by og say / og add,
outside the routine's verbs).

DMP frame. COUNT: one list, one label map `f`, one finite set `S`; survivors = one per label (`keepLast`), the top good
element sits inside the first `S.card` survivors. WHY-LINKS: sublist (survivors keep order), labels of survivors are
distinct (Nodup), everything before the top survivor is ≤ it hence good hence labelled in `S`, distinct labels in `S`
number at most `S.card`. TICKS: `keepLast_sublist`, `nodup_map_keepLast`, `mem_keepLast_of_top`, `prune_top_le`,
`mahaney_prune_core`. BREAK: `break_not_down_closed` (drop down-closure: [1,2,3], S = {1,3}, top 3 falls outside the
first 2 survivors) and `break_not_top` (drop "greatest": an earlier element of a fibre is not kept). -/

namespace MahaneyPrune

variable {α β : Type} [LinearOrder α] [DecidableEq β]

/-- The row's thinning: scan from the right, keep `a` only if no kept element has its label. -/
def keepLast (f : α → β) : List α → List α :=
  List.foldr (fun a acc => if acc.any (fun b => decide (f b = f a)) then acc else a :: acc) []

theorem keepLast_cons (f : α → β) (a : α) (t : List α) :
    keepLast f (a :: t) =
      if (keepLast f t).any (fun b => decide (f b = f a)) then keepLast f t else a :: keepLast f t := rfl

theorem keepLast_sublist (f : α → β) : ∀ l : List α, (keepLast f l).Sublist l
  | [] => List.Sublist.slnil
  | a :: t => by
    rw [keepLast_cons]
    split
    · exact (keepLast_sublist f t).cons a
    · exact (keepLast_sublist f t).cons_cons a

theorem nodup_map_keepLast (f : α → β) : ∀ l : List α, ((keepLast f l).map f).Nodup
  | [] => List.nodup_nil
  | a :: t => by
    rw [keepLast_cons]
    split
    · exact nodup_map_keepLast f t
    · rename_i h
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, nodup_map_keepLast f t⟩
      intro hm
      apply h
      obtain ⟨b, hb, hfb⟩ := List.mem_map.1 hm
      exact List.any_eq_true.2 ⟨b, hb, by simp [hfb]⟩

/-- The top element of its label class survives (ties allowed: the list is only nondecreasing). -/
theorem mem_keepLast_of_top (f : α → β) : ∀ (l : List α) (x : α), l.Pairwise (· ≤ ·) → x ∈ l →
    (∀ y ∈ l, f y = f x → y ≤ x) → x ∈ keepLast f l
  | [], x, _, hx, _ => by simp at hx
  | a :: t, x, hp, hx, htop => by
    rw [List.pairwise_cons] at hp
    rw [keepLast_cons]
    by_cases hxt : x ∈ t
    · have ih := mem_keepLast_of_top f t x hp.2 hxt (fun y hy => htop y (List.mem_cons_of_mem a hy))
      split
      · exact ih
      · exact List.mem_cons_of_mem a ih
    · have hxa : x = a := by
        rcases List.mem_cons.1 hx with h | h
        · exact h
        · exact absurd h hxt
      subst hxa
      split
      · rename_i h
        exfalso
        obtain ⟨b, hb, hfb⟩ := List.any_eq_true.1 h
        have hbt : b ∈ t := (keepLast_sublist f t).subset hb
        have h1 : x ≤ b := hp.1 b hbt
        have h2 : b ≤ x := htop b (List.mem_cons_of_mem x hbt) (by simpa using hfb)
        have : b = x := le_antisymm h2 h1
        exact hxt (this ▸ hbt)
      · exact List.mem_cons_self

/-- The middle element of `K1 ++ x :: K2` lies in every prefix longer than `K1`. -/
theorem mem_take_mid : ∀ (K1 : List α) (x : α) (K2 : List α) (n : ℕ), K1.length < n → x ∈ (K1 ++ x :: K2).take n
  | _, _, _, 0, h => absurd h (Nat.not_lt_zero _)
  | [], x, K2, n + 1, _ => by simp
  | a :: K1, x, K2, n + 1, h => by
    rw [List.cons_append, List.take_succ_cons]
    exact List.mem_cons_of_mem a (mem_take_mid K1 x K2 n (by simp at h; omega))

/-- Answer to the lead's two follow-ups, in Lean: a nondecreasing list suffices, and every hypothesis is needed only on
the list's own elements (down-closure along the list, membership in `S` as the predicate). -/
theorem prune_top_le (f : α → β) (S : Finset β) (L : List α) (x : α)
    (hsort : L.Pairwise (· ≤ ·))
    (hdown : ∀ a ∈ L, ∀ b ∈ L, a ≤ b → f b ∈ S → f a ∈ S)
    (hx : x ∈ L) (hxS : f x ∈ S) (htop : ∀ y ∈ L, f y ∈ S → y ≤ x) :
    x ∈ (keepLast f L).take S.card := by
  set K := keepLast f L with hKdef
  have hsub : K.Sublist L := keepLast_sublist f L
  have hK : x ∈ K := mem_keepLast_of_top f L x hsort hx (fun y hy hfy => htop y hy (hfy ▸ hxS))
  have hKsort : K.Pairwise (· ≤ ·) := hsort.sublist hsub
  have hnd : (K.map f).Nodup := nodup_map_keepLast f L
  obtain ⟨K1, K2, hsplit⟩ := List.append_of_mem hK
  -- everything in K1 ++ [x] is ≤ x, lies in L, hence is labelled in S
  have hle : ∀ z ∈ K1 ++ [x], z ≤ x := by
    intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · rw [hsplit, List.pairwise_append] at hKsort
      exact hKsort.2.2 z hz x List.mem_cons_self
    · simp at hz; exact le_of_eq hz
  have hinL : ∀ z ∈ K1 ++ [x], z ∈ L := by
    intro z hz
    apply hsub.subset
    rw [hsplit]
    rcases List.mem_append.1 hz with hz | hz
    · exact List.mem_append_left _ hz
    · simp at hz; subst hz; exact List.mem_append_right _ List.mem_cons_self
  have hinS : ∀ z ∈ K1 ++ [x], f z ∈ S := fun z hz => hdown z (hinL z hz) x hx (hle z hz) hxS
  have hsubl : (K1 ++ [x]).Sublist K := by
    rw [hsplit]
    exact (List.sublist_append_left (K1 ++ [x]) K2).trans (by simp)
  have hnd1 : ((K1 ++ [x]).map f).Nodup := hnd.sublist (hsubl.map f)
  have hcard : (K1 ++ [x]).length ≤ S.card := by
    have h1 : ((K1 ++ [x]).map f).toFinset ⊆ S := by
      intro b hb
      rw [List.mem_toFinset, List.mem_map] at hb
      obtain ⟨z, hz, rfl⟩ := hb
      exact hinS z hz
    have h2 := Finset.card_le_card h1
    rw [List.toFinset_card_of_nodup hnd1, List.length_map] at h2
    exact h2
  have hlt : K1.length < S.card := by simp at hcard; omega
  rw [hsplit]
  exact mem_take_mid K1 x K2 S.card hlt

/-- MAHANEY-PRUNE-CORE: the proposal's statement of row 06b6b48e0e24, unchanged (strict order, ambient hypotheses). -/
theorem mahaney_prune_core : ∀ {α β : Type} [LinearOrder α] [DecidableEq β] (P : α → Prop) (f : α → β) (S : Finset β)
    (L : List α) (x : α), (∀ a b, a ≤ b → P b → P a) → (∀ a, P a ↔ f a ∈ S) → L.Pairwise (· < ·) → x ∈ L → P x →
    (∀ y ∈ L, P y → y ≤ x) →
    let keepLast : List α → List α :=
      List.foldr (fun a acc => if acc.any (fun b => decide (f b = f a)) then acc else a :: acc) [];
    x ∈ (keepLast L).take S.card := by
  intro α β _ _ P f S L x hdown hP hsort hx hPx htop
  exact prune_top_le f S L x (hsort.imp le_of_lt)
    (fun a _ b _ hab hb => (hP a).1 (hdown a b hab ((hP b).2 hb))) hx ((hP x).1 hPx)
    (fun y hy hfy => htop y hy ((hP y).2 hfy))

/-- Break 1: without down-closure the top good element can fall outside the first `S.card` survivors. -/
theorem break_not_down_closed :
    ¬ ((3 : ℕ) ∈ (keepLast (fun n : ℕ => n) [1, 2, 3]).take ({1, 3} : Finset ℕ).card) := by
  decide

/-- Break 2: an element that is not the greatest of its label class is not kept. -/
theorem break_not_top :
    (1 : ℕ) ∉ keepLast (fun _ : ℕ => (0 : ℕ)) [1, 2] := by
  decide

end MahaneyPrune
