import Mathlib

/-!
# C7NoTriNoC5: a 7-vertex graph with no triangle and no 5-cycle is bipartite or a relabelled 7-cycle
(KBL toolkit, brick 2mw)

Need evidence: pnp hub row `c4f2c31fde37` (prove drafted L2 t0 r1 60p, owner `lead-not-equal`,
parent `ad4fb82e78d6`):
- Ask: "Structure: a 7-vertex graph with no triangle and no 5-cycle is bipartite or a relabelled
  7-cycle (shortest odd cycle has length 7, and any chord of it makes a 3- or 5-cycle)."
- Feeds `ad4fb82e78d6`: Finite Tardos-style test on 7 vertices.

DMP / PDL IM frame (verbose IM):
- SAY: For every graph `G` on `Fin 7`, if `G` has no triangle (`CliqueFree 3`) and no 5-cycle
  (no injective `v : Fin 5 → Fin 7` with `G.Adj (v i) (v (i + 1))`), then either `G` is
  2-coloured by a `Bool` function, or some relabelling `σ : Equiv.Perm (Fin 7)` identifies
  `G` with the 7-cycle `cyc = fromRel (fun i j => j = i + 1)`.
- COUNT: a shortest odd closed walk on 7 vertices has odd length between 3 and 7, so 3, 5 or 7;
  a chord of the 7-cycle has step 2, 3, 4 or 5 (steps 1 and 6 are the cycle edges).
- WHY-LINKS:
  1. `exists_shortest_odd`: not bipartite gives a shortest odd closed walk of length ≥ 3 that
     repeats no vertex except its two ends.
  2. `length_eq_seven`: length 3 is a triangle, length 5 is a 5-cycle, length > 7 is impossible,
     so the walk is a 7-cycle through every vertex.
  3. `triangle_of_step_two` / `triangle_of_step_five`: a chord of step 2 or 5 closes a triangle.
  4. `five_of_step_three` / `five_of_step_four`: a chord of step 3 or 4 closes a 5-cycle
     (`k → k+3 → k+4 → k+5 → k+6 → k`).
  5. `sigma` (`Equiv.ofBijective` from `gv_inj` and `gv_surj`) and `adj_iff_cyc`: edges of `G`
     are exactly the consecutive positions, i.e. the edges of `cyc`.
  6. `hub_c4f2c31fde37`: exact hub statement for `c4f2c31fde37`.
- BREAK: `break_triangle` (a triangle with no 5-cycle meets neither conclusion, so `CliqueFree 3`
  is needed), `break_five_cycle` (a triangle-free 5-cycle meets neither conclusion, so "no
  5-cycle" is needed).
- Block check: Mathlib only; no hub imports; no ETM/vII/vBox/vAPI claimed. Created with AI assistance.
-/


open SimpleGraph

namespace KBL.C7NoTriNoC5

variable {V : Type*} {G : SimpleGraph V}

/-- The segment of a closed walk from index `i` to index `j`, closed by `getVert i = getVert j`. -/
def seg {u : V} (p : G.Walk u u) (i j : ℕ) (hij : i ≤ j) (h : p.getVert i = p.getVert j) :
    G.Walk (p.getVert i) (p.getVert i) :=
  (((p.drop i).take (j - i)).copy rfl
    (by rw [Walk.drop_getVert, Nat.add_sub_cancel' hij])).copy rfl h.symm

theorem seg_length {u : V} (p : G.Walk u u) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.length)
    (h : p.getVert i = p.getVert j) : (seg p i j hij h).length = j - i := by
  simp [seg, Walk.take_length, Walk.drop_length]
  omega

theorem seg_getVert {u : V} (p : G.Walk u u) (i j : ℕ) (hij : i ≤ j)
    (h : p.getVert i = p.getVert j) (k : ℕ) (hk : k ≤ j - i) :
    (seg p i j hij h).getVert k = p.getVert (i + k) := by
  simp only [seg, Walk.getVert_copy, Walk.take_getVert, Walk.drop_getVert]
  rw [Nat.min_eq_right hk]

/-- The complementary closed walk: from `j` to the end, then from the start to `i`. -/
def comp {u : V} (p : G.Walk u u) (i j : ℕ) (h : p.getVert i = p.getVert j) :
    G.Walk (p.getVert j) (p.getVert j) :=
  (p.drop j).append ((p.take i).copy rfl h)

theorem comp_length {u : V} (p : G.Walk u u) (i j : ℕ) (hi : i ≤ p.length)
    (h : p.getVert i = p.getVert j) : (comp p i j h).length = p.length - j + i := by
  simp [comp, Walk.drop_length, Walk.take_length, Nat.min_eq_left hi]

/-- A shortest odd closed walk has no repeated vertex other than its two endpoints. -/
theorem shortest_odd_closed_nodup {u : V} (p : G.Walk u u) (hodd : Odd p.length)
    (hmin : ∀ (v : V) (q : G.Walk v v), Odd q.length → p.length ≤ q.length) :
    ∀ i j, i < j → j ≤ p.length → p.getVert i = p.getVert j → i = 0 ∧ j = p.length := by
  intro i j hij hj h
  by_contra hne
  have hi : i ≤ p.length := by omega
  have hs := seg_length p i j hij.le hj h
  have hc := comp_length p i j hi h
  have hslt : (seg p i j hij.le h).length < p.length := by
    by_contra hge
    have hge' : p.length ≤ (seg p i j hij.le h).length := Nat.le_of_not_gt hge
    have : j - i = p.length := by omega
    exact hne ⟨by omega, by omega⟩
  have hclt : (comp p i j h).length < p.length := by
    by_contra hge
    have hge' : p.length ≤ (comp p i j h).length := Nat.le_of_not_gt hge
    omega
  have hpar : Odd (seg p i j hij.le h).length ∨ Odd (comp p i j h).length := by
    rcases Nat.even_or_odd (seg p i j hij.le h).length with he | ho
    · right
      rw [Nat.odd_iff] at hodd ⊢
      rw [Nat.even_iff] at he
      omega
    · exact Or.inl ho
  rcases hpar with ho | ho
  · have := hmin _ _ ho
    omega
  · have := hmin _ _ ho
    omega

/-- If the graph is not bipartite, it has a closed walk of odd length that repeats no vertex
except at its two ends, of length at least 3. -/
theorem exists_shortest_odd [Finite V] (hb : ¬ G.IsBipartite) :
    ∃ (u : V) (p : G.Walk u u), Odd p.length ∧ 3 ≤ p.length ∧
      ∀ i j, i < j → j ≤ p.length → p.getVert i = p.getVert j → i = 0 ∧ j = p.length := by
  classical
  rw [isBipartite_iff_forall_walk_even_length] at hb
  push Not at hb
  obtain ⟨v, q, hq⟩ := hb
  have hq' : Odd q.length := hq
  let S : Set ℕ := {n | ∃ (v : V) (q : G.Walk v v), Odd q.length ∧ q.length = n}
  have hS : S.Nonempty := ⟨q.length, v, q, hq', rfl⟩
  obtain ⟨u, p, hp, hlen⟩ := Nat.sInf_mem hS
  have hmin : ∀ (v : V) (q : G.Walk v v), Odd q.length → p.length ≤ q.length := by
    intro v q hq
    rw [hlen]
    exact Nat.sInf_le ⟨v, q, hq, rfl⟩
  have h3 : 3 ≤ p.length := by
    -- length 0 even; length 1 loop impossible; length 2 even
    have hpos : 0 < p.length := by
      rcases Nat.eq_zero_or_pos p.length with h0 | h0
      · rw [h0] at hp; simp at hp
      · exact h0
    have hne1 : p.length ≠ 1 := by
      intro h1
      have hadj : G.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (by omega)
      rw [Walk.getVert_zero, show (1 : ℕ) = p.length by omega, Walk.getVert_length] at hadj
      exact G.loopless.irrefl _ hadj
    have hne2 : p.length ≠ 2 := by
      intro h2; rw [h2] at hp; simp [Nat.odd_iff] at hp
    omega
  exact ⟨u, p, hp, h3, shortest_odd_closed_nodup p hp hmin⟩

end KBL.C7NoTriNoC5

namespace More
variable {V : Type*} {G : SimpleGraph V}
open KBL.C7NoTriNoC5

theorem nodup_prefix {u : V} (p : G.Walk u u)
    (hn : ∀ i j, i < j → j ≤ p.length → p.getVert i = p.getVert j → i = 0 ∧ j = p.length) :
    ∀ i j, i < p.length → j < p.length → p.getVert i = p.getVert j → i = j := by
  intro i j hi hj h
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have := hn i j hlt (by omega) h; omega
  · exact heq
  · have := hn j i hgt (by omega) h.symm; omega

theorem length_le_card [Fintype V] {u : V} (p : G.Walk u u)
    (hn : ∀ i j, i < j → j ≤ p.length → p.getVert i = p.getVert j → i = 0 ∧ j = p.length) :
    p.length ≤ Fintype.card V := by
  have hinj : Function.Injective (fun i : Fin p.length => p.getVert i.val) := by
    intro a b hab
    exact Fin.ext (nodup_prefix p hn a b a.isLt b.isLt hab)
  simpa using Fintype.card_le_of_injective _ hinj

end More

namespace Fin7
open KBL.C7NoTriNoC5 More

/-- A 3-cycle gives a triangle, contradicting `CliqueFree 3`. -/
theorem not_length_three {G : SimpleGraph (Fin 7)} (hcf : G.CliqueFree 3) {u : Fin 7}
    (p : G.Walk u u) (h3 : p.length = 3)
    (hn : ∀ i j, i < j → j ≤ p.length → p.getVert i = p.getVert j → i = 0 ∧ j = p.length) : False := by
  have nd := nodup_prefix p hn
  have a01 : G.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (by omega)
  have a12 : G.Adj (p.getVert 1) (p.getVert 2) := p.adj_getVert_succ (by omega)
  have a20 : G.Adj (p.getVert 2) (p.getVert 0) := by
    have := p.adj_getVert_succ (i := 2) (by omega)
    rw [show (2 + 1 : ℕ) = p.length by omega, Walk.getVert_length] at this
    have h0 : p.getVert 0 = u := Walk.getVert_zero p
    rw [h0]; exact this
  have d01 : p.getVert 0 ≠ p.getVert 1 := fun h => by have := nd 0 1 (by omega) (by omega) h; omega
  have d12 : p.getVert 1 ≠ p.getVert 2 := fun h => by have := nd 1 2 (by omega) (by omega) h; omega
  have d02 : p.getVert 0 ≠ p.getVert 2 := fun h => by have := nd 0 2 (by omega) (by omega) h; omega
  apply hcf {p.getVert 0, p.getVert 1, p.getVert 2}
  rw [isNClique_iff]
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact a01
    · exact a20.symm
    · exact a01.symm
    · exact absurd rfl hxy
    · exact a12
    · exact a20
    · exact a12.symm
    · exact absurd rfl hxy
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using d12
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨d01, d02⟩

end Fin7

namespace Five
open KBL.C7NoTriNoC5 More

theorem not_length_five {G : SimpleGraph (Fin 7)}
    (hc5 : ¬ ∃ v : Fin 5 → Fin 7, Function.Injective v ∧ ∀ i : Fin 5, G.Adj (v i) (v (i + 1)))
    {u : Fin 7} (p : G.Walk u u) (h5 : p.length = 5)
    (hn : ∀ i j, i < j → j ≤ p.length → p.getVert i = p.getVert j → i = 0 ∧ j = p.length) : False := by
  apply hc5
  refine ⟨fun i => p.getVert i.val, ?_, ?_⟩
  · intro a b hab
    have nd := nodup_prefix p hn
    exact Fin.ext (nd a b (by omega) (by omega) hab)
  · intro i
    fin_cases i
    · exact p.adj_getVert_succ (i := 0) (by omega)
    · exact p.adj_getVert_succ (i := 1) (by omega)
    · exact p.adj_getVert_succ (i := 2) (by omega)
    · exact p.adj_getVert_succ (i := 3) (by omega)
    · show G.Adj (p.getVert 4) (p.getVert ((4 + 1 : Fin 5)).val)
      have hlast : G.Adj (p.getVert 4) u := by
        have := p.adj_getVert_succ (i := 4) (by omega)
        rwa [show (4 + 1 : ℕ) = p.length by omega, Walk.getVert_length] at this
      have : ((4 + 1 : Fin 5)).val = 0 := by decide
      rw [this]
      have h0 : p.getVert 0 = u := Walk.getVert_zero p
      rw [h0]
      exact hlast

end Five

namespace Seven
open KBL.C7NoTriNoC5 More

theorem length_eq_seven {G : SimpleGraph (Fin 7)} {u : Fin 7} (p : G.Walk u u)
    (hodd : Odd p.length) (h3 : 3 ≤ p.length)
    (hcf : G.CliqueFree 3)
    (hc5 : ¬ ∃ v : Fin 5 → Fin 7, Function.Injective v ∧ ∀ i : Fin 5, G.Adj (v i) (v (i + 1)))
    (hn : ∀ i j, i < j → j ≤ p.length → p.getVert i = p.getVert j → i = 0 ∧ j = p.length) :
    p.length = 7 := by
  have hle : p.length ≤ 7 := by simpa using length_le_card p hn
  have hne3 : p.length ≠ 3 := fun h => Fin7.not_length_three hcf p h hn
  have hne5 : p.length ≠ 5 := fun h => Five.not_length_five hc5 p h hn
  rw [Nat.odd_iff] at hodd
  omega

/-- Position on the 7-cycle, read modulo 7. -/
def gv {G : SimpleGraph (Fin 7)} {u : Fin 7} (p : G.Walk u u) (k : ℕ) : Fin 7 :=
  p.getVert (k % 7)

theorem gv_mod {G : SimpleGraph (Fin 7)} {u : Fin 7} (p : G.Walk u u) (k : ℕ) :
    gv p (k % 7) = gv p k := by simp [gv]

theorem gv_add_seven {G : SimpleGraph (Fin 7)} {u : Fin 7} (p : G.Walk u u) (k : ℕ) :
    gv p (k + 7) = gv p k := by simp [gv]

theorem gv_inj {G : SimpleGraph (Fin 7)} {u : Fin 7} (p : G.Walk u u) (h7 : p.length = 7)
    (hn : ∀ i j, i < j → j ≤ p.length → p.getVert i = p.getVert j → i = 0 ∧ j = p.length)
    {a b : ℕ} (ha : a < 7) (hb : b < 7) (h : p.getVert a = p.getVert b) : a = b :=
  nodup_prefix p hn a b (by omega) (by omega) h

theorem gv_surj {G : SimpleGraph (Fin 7)} {u : Fin 7} (p : G.Walk u u) (h7 : p.length = 7)
    (hn : ∀ i j, i < j → j ≤ p.length → p.getVert i = p.getVert j → i = 0 ∧ j = p.length)
    (x : Fin 7) : ∃ k, k < 7 ∧ p.getVert k = x := by
  have hinj : Function.Injective (fun i : Fin 7 => p.getVert i.val) := by
    intro a b hab
    exact Fin.ext (gv_inj p h7 hn a.isLt b.isLt hab)
  have hsurj : Function.Surjective (fun i : Fin 7 => p.getVert i.val) :=
    Finite.injective_iff_surjective.mp hinj
  obtain ⟨k, hk⟩ := hsurj x
  exact ⟨k.val, k.isLt, hk⟩

theorem gv_adj_succ {G : SimpleGraph (Fin 7)} {u : Fin 7} (p : G.Walk u u) (h7 : p.length = 7)
    (k : ℕ) : G.Adj (gv p k) (gv p (k + 1)) := by
  have hk : k % 7 < 7 := Nat.mod_lt _ (by omega)
  unfold gv
  by_cases h : k % 7 + 1 < 7
  · have : (k + 1) % 7 = k % 7 + 1 := by omega
    rw [this]
    exact p.adj_getVert_succ (by omega)
  · have h6 : k % 7 = 6 := by omega
    have : (k + 1) % 7 = 0 := by omega
    rw [this, h6]
    have hlast : G.Adj (p.getVert 6) u := by
      have := p.adj_getVert_succ (i := 6) (by omega)
      rwa [show (6 + 1 : ℕ) = p.length by omega, Walk.getVert_length] at this
    have h0 : p.getVert 0 = u := Walk.getVert_zero p
    rw [h0]
    exact hlast

end Seven

namespace Chord
open KBL.C7NoTriNoC5 More Seven

theorem triangle_of_step_two {G : SimpleGraph (Fin 7)} (hcf : G.CliqueFree 3) {u : Fin 7}
    (p : G.Walk u u) (h7 : p.length = 7)
    (hn : ∀ i j, i < j → j ≤ p.length → p.getVert i = p.getVert j → i = 0 ∧ j = p.length)
    (k : ℕ) (h : G.Adj (gv p k) (gv p (k + 2))) : False := by
  have a01 : G.Adj (gv p k) (gv p (k + 1)) := gv_adj_succ p h7 k
  have a12 : G.Adj (gv p (k + 1)) (gv p (k + 2)) := by
    simpa [Nat.add_assoc] using gv_adj_succ p h7 (k + 1)
  have d01 : gv p k ≠ gv p (k + 1) := by
    intro he
    have := gv_inj p h7 hn (a := k % 7) (b := (k + 1) % 7) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
      (by simpa [gv] using he)
    omega
  have d12 : gv p (k + 1) ≠ gv p (k + 2) := by
    intro he
    have := gv_inj p h7 hn (a := (k + 1) % 7) (b := (k + 2) % 7) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
      (by simpa [gv] using he)
    omega
  have d02 : gv p k ≠ gv p (k + 2) := h.ne
  apply hcf {gv p k, gv p (k + 1), gv p (k + 2)}
  rw [isNClique_iff]
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact a01
    · exact h
    · exact a01.symm
    · exact absurd rfl hxy
    · exact a12
    · exact h.symm
    · exact a12.symm
    · exact absurd rfl hxy
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using d12
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨d01, d02⟩

end Chord

namespace Chord5
open KBL.C7NoTriNoC5 More Seven

theorem five_of_step_three {G : SimpleGraph (Fin 7)}
    (hc5 : ¬ ∃ v : Fin 5 → Fin 7, Function.Injective v ∧ ∀ i : Fin 5, G.Adj (v i) (v (i + 1)))
    {u : Fin 7} (p : G.Walk u u) (h7 : p.length = 7)
    (hn : ∀ i j, i < j → j ≤ p.length → p.getVert i = p.getVert j → i = 0 ∧ j = p.length)
    (k : ℕ) (h : G.Adj (gv p k) (gv p (k + 3))) : False := by
  apply hc5
  -- the 5-cycle k → k+3 → k+4 → k+5 → k+6 → k
  let off : Fin 5 → ℕ := ![0, 3, 4, 5, 6]
  let v : Fin 5 → Fin 7 := fun i => gv p (k + off i)
  have hinj : ∀ a b : Fin 5, gv p (k + off a) = gv p (k + off b) → a = b := by
    have key : ∀ x y : ℕ, x < 7 → y < 7 → gv p (k + x) = gv p (k + y) → x = y := by
      intro x y hx hy hxy
      have := gv_inj p h7 hn (a := (k + x) % 7) (b := (k + y) % 7)
        (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (by simpa [gv] using hxy)
      omega
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    all_goals first
      | rfl
      | (exfalso; have := key _ _ (by decide) (by decide) hab; revert this; decide)
  refine ⟨v, fun a b hab => hinj a b hab, ?_⟩
  intro i
  fin_cases i
  · exact h
  · simpa [v, off, Nat.add_assoc] using gv_adj_succ p h7 (k + 3)
  · simpa [v, off, Nat.add_assoc] using gv_adj_succ p h7 (k + 4)
  · simpa [v, off, Nat.add_assoc] using gv_adj_succ p h7 (k + 5)
  · show G.Adj (gv p (k + 6)) (gv p (k + 0))
    have := gv_adj_succ p h7 (k + 6)
    have e : gv p (k + 6 + 1) = gv p (k + 0) := by
      unfold gv; congr 1; omega
    rwa [e] at this

end Chord5

namespace Chords
open KBL.C7NoTriNoC5 More Seven Chord Chord5

/-- `gv` only sees its index modulo 7. -/
theorem gv_congr {G : SimpleGraph (Fin 7)} {u : Fin 7} (p : G.Walk u u) {a b : ℕ}
    (h : a % 7 = b % 7) : gv p a = gv p b := by
  unfold gv; rw [h]

/-- Distinct positions on the 7-cycle give distinct vertices. -/
theorem gv_ne {G : SimpleGraph (Fin 7)} {u : Fin 7} (p : G.Walk u u) (h7 : p.length = 7)
    (hn : ∀ i j, i < j → j ≤ p.length → p.getVert i = p.getVert j → i = 0 ∧ j = p.length)
    {a b : ℕ} (h : a % 7 ≠ b % 7) : gv p a ≠ gv p b := by
  intro he
  exact h (gv_inj p h7 hn (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (by simpa [gv] using he))

/-- Step 5 is step 2 read backwards: `k → k+5` is the chord `(k+5) → (k+5)+2`. -/
theorem triangle_of_step_five {G : SimpleGraph (Fin 7)} (hcf : G.CliqueFree 3) {u : Fin 7}
    (p : G.Walk u u) (h7 : p.length = 7)
    (hn : ∀ i j, i < j → j ≤ p.length → p.getVert i = p.getVert j → i = 0 ∧ j = p.length)
    (k : ℕ) (h : G.Adj (gv p k) (gv p (k + 5))) : False := by
  apply triangle_of_step_two hcf p h7 hn (k + 5)
  have e1 : gv p (k + 5 + 2) = gv p k := gv_congr p (by omega)
  rw [e1]
  exact h.symm

/-- Step 4 is step 3 read backwards: `k → k+4` is the chord `(k+4) → (k+4)+3`. -/
theorem five_of_step_four {G : SimpleGraph (Fin 7)}
    (hc5 : ¬ ∃ v : Fin 5 → Fin 7, Function.Injective v ∧ ∀ i : Fin 5, G.Adj (v i) (v (i + 1)))
    {u : Fin 7} (p : G.Walk u u) (h7 : p.length = 7)
    (hn : ∀ i j, i < j → j ≤ p.length → p.getVert i = p.getVert j → i = 0 ∧ j = p.length)
    (k : ℕ) (h : G.Adj (gv p k) (gv p (k + 4))) : False := by
  apply five_of_step_three hc5 p h7 hn (k + 4)
  have e1 : gv p (k + 4 + 3) = gv p k := gv_congr p (by omega)
  rw [e1]
  exact h.symm

/-- Every edge of `G` joins consecutive positions of the 7-cycle. -/
theorem step_of_adj {G : SimpleGraph (Fin 7)} (hcf : G.CliqueFree 3)
    (hc5 : ¬ ∃ v : Fin 5 → Fin 7, Function.Injective v ∧ ∀ i : Fin 5, G.Adj (v i) (v (i + 1)))
    {u : Fin 7} (p : G.Walk u u) (h7 : p.length = 7)
    (hn : ∀ i j, i < j → j ≤ p.length → p.getVert i = p.getVert j → i = 0 ∧ j = p.length)
    (a b : ℕ) (h : G.Adj (gv p a) (gv p b)) :
    b % 7 = (a + 1) % 7 ∨ b % 7 = (a + 6) % 7 := by
  set d := (b + 7 - a % 7) % 7 with hd
  have hd7 : d < 7 := Nat.mod_lt _ (by omega)
  have hb : gv p b = gv p (a + d) := by
    apply gv_congr
    have := Nat.mod_lt a (show 0 < 7 by omega)
    omega
  have hne : a % 7 ≠ b % 7 := by
    intro he
    exact h.ne (gv_congr p he)
  have hd0 : d ≠ 0 := by
    intro h0
    apply hne
    have := Nat.mod_lt a (show 0 < 7 by omega)
    have := Nat.mod_lt b (show 0 < 7 by omega)
    omega
  have hadj : G.Adj (gv p a) (gv p (a + d)) := hb ▸ h
  interval_cases d
  · exact absurd rfl hd0
  · left
    have := Nat.mod_lt a (show 0 < 7 by omega)
    have := Nat.mod_lt b (show 0 < 7 by omega)
    omega
  · exact (triangle_of_step_two hcf p h7 hn a hadj).elim
  · exact (five_of_step_three hc5 p h7 hn a hadj).elim
  · exact (five_of_step_four hc5 p h7 hn a hadj).elim
  · exact (triangle_of_step_five hcf p h7 hn a hadj).elim
  · right
    have := Nat.mod_lt a (show 0 < 7 by omega)
    have := Nat.mod_lt b (show 0 < 7 by omega)
    omega

end Chords

namespace Hub
open KBL.C7NoTriNoC5 More Seven Chords

/-- The hub's 7-cycle `cyc`. -/
def cyc : SimpleGraph (Fin 7) := SimpleGraph.fromRel (fun i j : Fin 7 ↦ j = i + 1)

theorem cyc_adj (x y : Fin 7) : cyc.Adj x y ↔ x ≠ y ∧ (y = x + 1 ∨ x = y + 1) := Iff.rfl

/-- `x + 1 = y` on `Fin 7` means the values differ by one step forward. -/
theorem fin_succ_eq_iff (x y : Fin 7) : y = x + 1 ↔ y.val = (x.val + 1) % 7 := by
  constructor
  · rintro rfl; simp [Fin.val_add]
  · intro h; exact Fin.ext (by rw [h]; simp [Fin.val_add])

/-- The position of a vertex on the 7-cycle. -/
noncomputable def pos {G : SimpleGraph (Fin 7)} {u : Fin 7} (p : G.Walk u u) (h7 : p.length = 7)
    (hn : ∀ i j, i < j → j ≤ p.length → p.getVert i = p.getVert j → i = 0 ∧ j = p.length)
    (x : Fin 7) : Fin 7 :=
  ⟨Classical.choose (gv_surj p h7 hn x), (Classical.choose_spec (gv_surj p h7 hn x)).1⟩

theorem gv_pos {G : SimpleGraph (Fin 7)} {u : Fin 7} (p : G.Walk u u) (h7 : p.length = 7)
    (hn : ∀ i j, i < j → j ≤ p.length → p.getVert i = p.getVert j → i = 0 ∧ j = p.length)
    (x : Fin 7) : gv p (pos p h7 hn x).val = x := by
  have hs := (Classical.choose_spec (gv_surj p h7 hn x)).2
  unfold gv pos
  simp only
  rwa [Nat.mod_eq_of_lt (Classical.choose_spec (gv_surj p h7 hn x)).1]

/-- The relabelling `σ` sending each vertex to its position on the 7-cycle. -/
noncomputable def sigma {G : SimpleGraph (Fin 7)} {u : Fin 7} (p : G.Walk u u) (h7 : p.length = 7)
    (hn : ∀ i j, i < j → j ≤ p.length → p.getVert i = p.getVert j → i = 0 ∧ j = p.length) :
    Equiv.Perm (Fin 7) :=
  Equiv.ofBijective (pos p h7 hn) <| by
    have hinj : Function.Injective (pos p h7 hn) := by
      intro x y hxy
      have hx := gv_pos p h7 hn x
      have hy := gv_pos p h7 hn y
      rw [hxy] at hx
      exact hx.symm.trans hy
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

theorem sigma_apply {G : SimpleGraph (Fin 7)} {u : Fin 7} (p : G.Walk u u) (h7 : p.length = 7)
    (hn : ∀ i j, i < j → j ≤ p.length → p.getVert i = p.getVert j → i = 0 ∧ j = p.length)
    (x : Fin 7) : sigma p h7 hn x = pos p h7 hn x := rfl

/-- With no triangle and no 5-cycle, the 7-cycle walk carries every edge of `G` and nothing else. -/
theorem adj_iff_cyc {G : SimpleGraph (Fin 7)} (hcf : G.CliqueFree 3)
    (hc5 : ¬ ∃ v : Fin 5 → Fin 7, Function.Injective v ∧ ∀ i : Fin 5, G.Adj (v i) (v (i + 1)))
    {u : Fin 7} (p : G.Walk u u) (h7 : p.length = 7)
    (hn : ∀ i j, i < j → j ≤ p.length → p.getVert i = p.getVert j → i = 0 ∧ j = p.length)
    (x y : Fin 7) : G.Adj x y ↔ cyc.Adj (sigma p h7 hn x) (sigma p h7 hn y) := by
  set a := (pos p h7 hn x).val with ha
  set b := (pos p h7 hn y).val with hb
  have hax : gv p a = x := gv_pos p h7 hn x
  have hby : gv p b = y := gv_pos p h7 hn y
  have ha7 : a < 7 := (pos p h7 hn x).isLt
  have hb7 : b < 7 := (pos p h7 hn y).isLt
  simp only [sigma_apply]
  rw [cyc_adj]
  constructor
  · intro h
    have h' : G.Adj (gv p a) (gv p b) := by rw [hax, hby]; exact h
    have hstep := step_of_adj hcf hc5 p h7 hn a b h'
    have hab : a ≠ b := by
      intro he
      apply h.ne
      rw [← hax, ← hby, he]
    refine ⟨fun he => hab (congrArg Fin.val he), ?_⟩
    rcases hstep with h1 | h6
    · left
      rw [fin_succ_eq_iff]
      show (pos p h7 hn y).val = ((pos p h7 hn x).val + 1) % 7
      have := h1
      rw [Nat.mod_eq_of_lt hb7] at this
      exact this
    · right
      rw [fin_succ_eq_iff]
      -- b + 6 ≡ a, so a ≡ b + 1
      have : a % 7 = (b + 1) % 7 := by omega
      show (pos p h7 hn x).val = ((pos p h7 hn y).val + 1) % 7
      rw [Nat.mod_eq_of_lt ha7] at this
      exact this
  · rintro ⟨-, h1 | h6⟩
    · rw [fin_succ_eq_iff] at h1
      have h1' : b = (a + 1) % 7 := by
        simpa [Nat.mod_eq_of_lt hb7] using h1
      have := gv_adj_succ p h7 a
      have e : gv p (a + 1) = y := by
        rw [← hby]; exact gv_congr p (by simp [h1'])
      rw [e, hax] at this
      exact this
    · rw [fin_succ_eq_iff] at h6
      have h6' : a = (b + 1) % 7 := by
        simpa [Nat.mod_eq_of_lt ha7] using h6
      have := gv_adj_succ p h7 b
      have e : gv p (b + 1) = x := by
        rw [← hax]; exact gv_congr p (by simp [h6'])
      rw [e, hby] at this
      exact this.symm

/-- A 2-colouring by `Fin 2` gives one by `Bool`. -/
theorem bool_colouring_of_bipartite {G : SimpleGraph (Fin 7)} (hb : G.IsBipartite) :
    ∃ f : Fin 7 → Bool, ∀ a b, G.Adj a b → f a ≠ f b := by
  obtain ⟨c⟩ := hb
  refine ⟨fun x => decide (c x = 0), ?_⟩
  intro a b hab he
  have hne := c.valid hab
  apply hne
  have ha := (c a).isLt
  have hb' := (c b).isLt
  simp only [decide_eq_decide] at he
  apply Fin.ext
  by_cases h0 : c a = 0
  · have : c b = 0 := he.mp h0
    rw [h0, this]
  · have hnb : ¬ c b = 0 := fun h => h0 (he.mpr h)
    have e1 : (c a).val = 1 := by
      have : (c a).val ≠ 0 := fun h => h0 (Fin.ext h)
      omega
    have e2 : (c b).val = 1 := by
      have : (c b).val ≠ 0 := fun h => hnb (Fin.ext h)
      omega
    rw [e1, e2]

set_option linter.unusedVariables false in
/-- Exact hub statement of `c4f2c31fde37`. -/
theorem hub_c4f2c31fde37 :
    let E : List (Fin 7 × Fin 7) := (List.finRange 7).flatMap (fun a ↦ ((List.finRange 7).filter (fun b ↦ decide (a.val + 1 ≤ b.val))).map (fun b ↦ (a, b))); let tri : (Fin 7 → Fin 7 → Bool) → Bool := fun x ↦ decide (∃ a b c : Fin 7, a.val + 1 ≤ b.val ∧ b.val + 1 ≤ c.val ∧ x a b = true ∧ x b c = true ∧ x a c = true); let ed : (Fin 7 → Fin 7 → Bool) → Fin 7 → Fin 7 → Bool := fun x a b ↦ if a.val ≤ b.val then x a b else x b a; let c5 : (Fin 7 → Fin 7 → Bool) → Bool := fun x ↦ decide (∃ v : Fin 5 → Fin 7, Function.Injective v ∧ ∀ i : Fin 5, ed x (v i) (v (i + 1)) = true); let cyc : SimpleGraph (Fin 7) := SimpleGraph.fromRel (fun i j : Fin 7 ↦ j = i + 1);
    ∀ G : SimpleGraph (Fin 7), G.CliqueFree 3 → (¬ ∃ v : Fin 5 → Fin 7, Function.Injective v ∧ ∀ i : Fin 5, G.Adj (v i) (v (i + 1))) → (∃ f : Fin 7 → Bool, ∀ a b, G.Adj a b → f a ≠ f b) ∨ ∃ σ : Equiv.Perm (Fin 7), ∀ a b, G.Adj a b ↔ cyc.Adj (σ a) (σ b) := by
  intro _E _tri _ed _c5 _cyc G hcf hc5
  by_cases hb : G.IsBipartite
  · exact Or.inl (bool_colouring_of_bipartite hb)
  · right
    obtain ⟨u, p, hodd, h3, hn⟩ := exists_shortest_odd (G := G) hb
    have h7 : p.length = 7 := length_eq_seven p hodd h3 hcf hc5 hn
    exact ⟨sigma p h7 hn, adj_iff_cyc hcf hc5 p h7 hn⟩

end Hub

namespace Break
open Hub

/-- The triangle `0-1-2` on `Fin 7` (vertices 3..6 isolated). -/
def triG : SimpleGraph (Fin 7) := SimpleGraph.fromRel fun a b =>
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0)

/-- The 5-cycle `0-1-2-3-4-0` on `Fin 7` (vertices 5, 6 isolated). -/
def c5G : SimpleGraph (Fin 7) := SimpleGraph.fromRel fun a b =>
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 0)

instance : DecidableRel triG.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ _))

instance : DecidableRel c5G.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ _))

instance : DecidableRel cyc.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ _))

/-- An isolated vertex rules out being a relabelled 7-cycle: every vertex of `cyc` has a neighbour. -/
theorem not_relabelled_of_isolated {G : SimpleGraph (Fin 7)} (x : Fin 7) (hx : ∀ y, ¬ G.Adj x y) :
    ¬ ∃ σ : Equiv.Perm (Fin 7), ∀ a b, G.Adj a b ↔ cyc.Adj (σ a) (σ b) := by
  rintro ⟨σ, hσ⟩
  have h1 : cyc.Adj (σ x) (σ x + 1) := by
    rw [cyc_adj]
    refine ⟨?_, Or.inl rfl⟩
    intro he
    have := congrArg Fin.val he
    simp [Fin.val_add] at this
    omega
  have := (hσ x (σ.symm (σ x + 1))).mpr (by simpa using h1)
  exact hx _ this

/-- Break: the triangle satisfies "no 5-cycle" but neither conclusion, so `CliqueFree 3` is needed. -/
theorem break_triangle :
    (¬ ∃ v : Fin 5 → Fin 7, Function.Injective v ∧ ∀ i : Fin 5, triG.Adj (v i) (v (i + 1))) ∧
    ¬ ((∃ f : Fin 7 → Bool, ∀ a b, triG.Adj a b → f a ≠ f b) ∨
      ∃ σ : Equiv.Perm (Fin 7), ∀ a b, triG.Adj a b ↔ cyc.Adj (σ a) (σ b)) := by
  constructor
  · rintro ⟨v, hinj, hadj⟩
    have hsmall : ∀ i : Fin 5, (v i).val < 3 := by
      intro i
      have h := hadj i
      have h' := hadj (i + 4)
      have e : i + 4 + 1 = i := by fin_cases i <;> decide
      rw [e] at h'
      simp only [triG, SimpleGraph.fromRel_adj] at h h'
      revert h h'
      generalize v i = x
      generalize v (i + 1) = y
      generalize v (i + 4) = z
      revert x y z
      decide
    have himg : ∀ i : Fin 5, v i = 0 ∨ v i = 1 ∨ v i = 2 := by
      intro i
      have := hsmall i
      have : (v i).val = 0 ∨ (v i).val = 1 ∨ (v i).val = 2 := by omega
      rcases this with h | h | h
      · left; exact Fin.ext h
      · right; left; exact Fin.ext h
      · right; right; exact Fin.ext h
    -- 5 injective values into a 3-element set
    have : Fintype.card (Fin 5) ≤ Fintype.card ({0, 1, 2} : Finset (Fin 7)) := by
      have hinj' : Function.Injective (fun i : Fin 5 => (⟨v i, by
          have := himg i
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact this⟩ : ({0, 1, 2} : Finset (Fin 7)))) := by
        intro i j hij
        apply hinj
        exact congrArg Subtype.val hij
      simpa using Fintype.card_le_of_injective _ hinj'
    have hc : Fintype.card ({0, 1, 2} : Finset (Fin 7)) = 3 := by decide
    simp only [Fintype.card_fin] at this
    omega
  · rintro (⟨f, hf⟩ | hcyc)
    · have a01 : triG.Adj 0 1 := by decide
      have a12 : triG.Adj 1 2 := by decide
      have a20 : triG.Adj 2 0 := by decide
      have h01 := hf 0 1 a01
      have h12 := hf 1 2 a12
      have h20 := hf 2 0 a20
      revert h01 h12 h20
      cases f 0 <;> cases f 1 <;> cases f 2 <;> decide
    · exact not_relabelled_of_isolated (G := triG) 3 (by decide) hcyc

/-- Break: the 5-cycle is triangle-free but neither conclusion, so "no 5-cycle" is needed. -/
theorem break_five_cycle :
    c5G.CliqueFree 3 ∧
    ¬ ((∃ f : Fin 7 → Bool, ∀ a b, c5G.Adj a b → f a ≠ f b) ∨
      ∃ σ : Equiv.Perm (Fin 7), ∀ a b, c5G.Adj a b ↔ cyc.Adj (σ a) (σ b)) := by
  constructor
  · intro t ht
    rw [isNClique_iff] at ht
    obtain ⟨hcl, hcard⟩ := ht
    have hall : ∀ a b c : Fin 7, a ≠ b → a ≠ c → b ≠ c → ¬ (c5G.Adj a b ∧ c5G.Adj a c ∧ c5G.Adj b c) := by decide
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
    have h1 := hcl (by simp) (by simp) hxy
    have h2 := hcl (by simp) (by simp) hxz
    have h3 := hcl (by simp) (by simp) hyz
    exact hall x y z hxy hxz hyz ⟨h1, h2, h3⟩
  · rintro (⟨f, hf⟩ | hcyc)
    · have h01 := hf 0 1 (by decide)
      have h12 := hf 1 2 (by decide)
      have h23 := hf 2 3 (by decide)
      have h34 := hf 3 4 (by decide)
      have h40 := hf 4 0 (by decide)
      revert h01 h12 h23 h34 h40
      cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;> decide
    · exact not_relabelled_of_isolated (G := c5G) 5 (by decide) hcyc

end Break

#print axioms Hub.hub_c4f2c31fde37
#print axioms Break.break_triangle
#print axioms Break.break_five_cycle
