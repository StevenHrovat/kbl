import Mathlib

/-!
Brick: maximal clique of a chordal supergraph has no full component.
Target: pnp hub row 56d256767ade ("MAXIMAL CLIQUE OF A CHORDAL SUPERGRAPH HAS NO FULL COMPONENT",
named theorem step, Bouchitte-Todinca 2001 Theorem 3.15 Part 1 for LVV 2014 Step 1).

Proof sketch: pick a vertex set C' of least size among nonempty h-connected subsets of C whose
h-neighbourhood covers Omega (C itself qualifies, since a-edges are h-edges). C' is not a singleton,
because then Omega plus that vertex would be an h-clique. The h-graph induced on C' has two distinct
non-cutvertices v1, v2 (ends of a longest path). Each has a private Omega vertex x_i whose only
h-neighbour in C' is v_i. Then x1 != x2 and v1-x1-x2-v2 followed by a shortest h-path v2 -> v1 in C'
is an induced cycle of length >= 4 in h. Contradiction.
-/

namespace ChordalFullComponent

open Finset

variable {m : ℕ}

/-- `RT r S p q`: `p` reaches `q` by `r`-edges that stay inside `S`. -/
def RT (r : Fin m → Fin m → Bool) (S : Finset (Fin m)) (p q : Fin m) : Prop :=
  Relation.ReflTransGen (fun x y : Fin m ↦ x ∈ S ∧ y ∈ S ∧ r x y = true) p q

/-- `Conn r S`: every two vertices of `S` are joined inside `S` by `r`-edges. -/
def Conn (r : Fin m → Fin m → Bool) (S : Finset (Fin m)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, RT r S p q

lemma RT.start_mem {r : Fin m → Fin m → Bool} {S : Finset (Fin m)} {p q : Fin m} (h : RT r S p q)
    (hne : p ≠ q) : p ∈ S := by
  induction h with
  | refl => exact absurd rfl hne
  | @tail b c _ hbc ih =>
    by_cases hb : p = b
    · rw [hb]; exact hbc.1
    · exact ih hb

lemma RT.end_mem {r : Fin m → Fin m → Bool} {S : Finset (Fin m)} {p q : Fin m} (h : RT r S p q)
    (hne : p ≠ q) : q ∈ S := by
  induction h with
  | refl => exact absurd rfl hne
  | tail _ hbc _ => exact hbc.2.1

lemma RT.mono {r : Fin m → Fin m → Bool} {S T : Finset (Fin m)} (hST : S ⊆ T) {p q : Fin m}
    (h : RT r S p q) : RT r T p q := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail ⟨hST hbc.1, hST hbc.2.1, hbc.2.2⟩

lemma RT.mono_rel {r r' : Fin m → Fin m → Bool} (hrr : ∀ x y, r x y = true → r' x y = true)
    {S : Finset (Fin m)} {p q : Fin m} (h : RT r S p q) : RT r' S p q := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail ⟨hbc.1, hbc.2.1, hrr _ _ hbc.2.2⟩

lemma RT.single {r : Fin m → Fin m → Bool} {S : Finset (Fin m)} {p q : Fin m}
    (hp : p ∈ S) (hq : q ∈ S) (hpq : r p q = true) : RT r S p q :=
  Relation.ReflTransGen.single ⟨hp, hq, hpq⟩


/-- Walks as lists: `Chain r S l p q` says `l` lists the vertices after `p`, ends at `q`,
all vertices in `S`, consecutive vertices `r`-adjacent. -/
def Chain (r : Fin m → Fin m → Bool) (S : Finset (Fin m)) : List (Fin m) → Fin m → Fin m → Prop
  | [], p, q => p = q ∧ p ∈ S
  | b :: l, p, q => p ∈ S ∧ r p b = true ∧ Chain r S l b q

lemma Chain.start_mem {r : Fin m → Fin m → Bool} {S : Finset (Fin m)} {l : List (Fin m)}
    {p q : Fin m} (h : Chain r S l p q) : p ∈ S := by
  cases l with
  | nil => exact h.1 ▸ h.2
  | cons b l => exact h.1

lemma Chain.end_mem {r : Fin m → Fin m → Bool} {S : Finset (Fin m)} :
    ∀ {l : List (Fin m)} {p q : Fin m}, Chain r S l p q → q ∈ S
  | [], _, _, h => h.1 ▸ h.2
  | _ :: _, _, _, h => Chain.end_mem h.2.2

lemma Chain.toRT {r : Fin m → Fin m → Bool} {S : Finset (Fin m)} :
    ∀ {l : List (Fin m)} {p q : Fin m}, Chain r S l p q → RT r S p q
  | [], _, _, h => by rw [h.1]; exact Relation.ReflTransGen.refl
  | _ :: l, _, _, h =>
    Relation.ReflTransGen.head ⟨h.1, Chain.start_mem (l := l) h.2.2, h.2.1⟩ (Chain.toRT h.2.2)

lemma append_chain {r : Fin m → Fin m → Bool} {S : Finset (Fin m)} {b c : Fin m}
    (hbc : b ∈ S ∧ c ∈ S ∧ r b c = true) :
    ∀ {l : List (Fin m)} {p : Fin m}, Chain r S l p b → Chain r S (l ++ [c]) p c
  | [], _p, h => ⟨h.1 ▸ hbc.1, h.1 ▸ hbc.2.2, rfl, hbc.2.1⟩
  | _ :: _, _, h => ⟨h.1, h.2.1, append_chain hbc h.2.2⟩

lemma RT.toChain {r : Fin m → Fin m → Bool} {S : Finset (Fin m)} {p q : Fin m} (hp : p ∈ S)
    (h : RT r S p q) : ∃ l, Chain r S l p q := by
  induction h with
  | refl => exact ⟨[], rfl, hp⟩
  | @tail b c hab hbc ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨l ++ [c], append_chain hbc hl⟩

lemma Chain.mono {r : Fin m → Fin m → Bool} {S T : Finset (Fin m)} (hST : S ⊆ T) :
    ∀ {l : List (Fin m)} {p q : Fin m}, Chain r S l p q → Chain r T l p q
  | [], _, _, h => ⟨h.1, hST h.2⟩
  | _ :: _, _, _, h => ⟨hST h.1, h.2.1, Chain.mono hST h.2.2⟩

/-- All vertices of the walk, including the start. -/
def verts (l : List (Fin m)) (p : Fin m) : List (Fin m) := p :: l

lemma Chain.verts_mem {r : Fin m → Fin m → Bool} {S : Finset (Fin m)} :
    ∀ {l : List (Fin m)} {p q : Fin m}, Chain r S l p q → ∀ x ∈ verts l p, x ∈ S
  | [], _, _, h, x, hx => by
    simp only [verts, List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [hx]; exact h.1 ▸ h.2
  | b :: l, p, q, h, x, hx => by
    simp only [verts, List.mem_cons] at hx
    rcases hx with hx | hx
    · rw [hx]; exact h.1
    · exact Chain.verts_mem (l := l) h.2.2 x (by simpa [verts] using hx)

/-- The walk through the vertices `verts l p`. Consecutive entries are adjacent if `Chain`. -/
lemma Chain.adj_get {r : Fin m → Fin m → Bool} {S : Finset (Fin m)} :
    ∀ {l : List (Fin m)} {p q : Fin m}, Chain r S l p q →
      ∀ i (hi : i + 1 < (verts l p).length),
        r ((verts l p)[i]'(by omega)) ((verts l p)[i + 1]'hi) = true
  | [], p, q, h, i, hi => by simp [verts] at hi
  | b :: l, p, q, h, i, hi => by
    cases i with
    | zero =>
      simp only [verts, List.getElem_cons_zero, List.getElem_cons_succ]
      exact h.2.1
    | succ i =>
      simp only [verts, List.getElem_cons_succ]
      exact Chain.adj_get (l := l) h.2.2 i (by simpa [verts] using hi)

lemma verts_get_last {l : List (Fin m)} {p q : Fin m} (r : Fin m → Fin m → Bool)
    (S : Finset (Fin m)) (h : Chain r S l p q) : (verts l p).getLast (by simp [verts]) = q := by
  induction l generalizing p with
  | nil =>
    obtain ⟨rfl, _⟩ := h
    simp [verts]
  | cons b l ih =>
    simp only [verts, List.getLast_cons_cons]
    exact ih h.2.2


lemma append_chain_list {r : Fin m → Fin m → Bool} {S : Finset (Fin m)} :
    ∀ {l₁ : List (Fin m)} {p b : Fin m}, Chain r S l₁ p b →
      ∀ {l₂ : List (Fin m)} {q : Fin m}, Chain r S l₂ b q → Chain r S (l₁ ++ l₂) p q
  | [], p, b, h, l₂, q, h₂ => by
    obtain ⟨rfl, _⟩ := h
    simpa using h₂
  | _ :: _, _, _, h, l₂, q, h₂ => ⟨h.1, h.2.1, append_chain_list h.2.2 h₂⟩


lemma verts_length (l : List (Fin m)) (p : Fin m) : (verts l p).length = l.length + 1 := by
  simp [verts]

lemma verts_head (l : List (Fin m)) (p : Fin m) : (verts l p)[0]'(by simp [verts]) = p := by
  simp [verts]

lemma Chain.tail_chain {r : Fin m → Fin m → Bool} {S : Finset (Fin m)} {b : Fin m}
    {l : List (Fin m)} {p q : Fin m} (h : Chain r S (b :: l) p q) : Chain r S l b q := h.2.2

/-- The walk read from index `i` onwards. -/
lemma Chain.drop {r : Fin m → Fin m → Bool} {S : Finset (Fin m)} :
    ∀ {l : List (Fin m)} {p q : Fin m}, Chain r S l p q →
      ∀ i (hi : i < (verts l p).length), Chain r S ((verts l p).drop (i + 1)) ((verts l p)[i]'hi) q
  | [], p, q, h, i, hi => by
    have : i = 0 := by simp [verts] at hi; omega
    subst this
    simp only [verts, List.drop, List.getElem_cons_zero]
    exact ⟨h.1, h.2⟩
  | b :: l, p, q, h, i, hi => by
    cases i with
    | zero =>
      simp only [verts, List.drop_succ_cons, List.drop_zero, List.getElem_cons_zero]
      exact h
    | succ i =>
      have hi' : i < (verts l b).length := by simp [verts] at hi ⊢; omega
      have := Chain.drop (l := l) h.2.2 i hi'
      simpa [verts] using this

/-- The walk read up to index `j`, provided the step `j → j+1` is replaced by an edge to `z`. -/
lemma Chain.take_step {r : Fin m → Fin m → Bool} {S : Finset (Fin m)} {z : Fin m} (hz : z ∈ S) :
    ∀ {l : List (Fin m)} {p q : Fin m}, Chain r S l p q →
      ∀ j (hj : j < (verts l p).length), r ((verts l p)[j]'hj) z = true →
        Chain r S (((verts l p).drop 1).take j ++ [z]) p z
  | [], p, q, h, j, hj, hadj => by
    have : j = 0 := by simp [verts] at hj; omega
    subst this
    simp only [verts, List.getElem_cons_zero] at hadj
    exact ⟨h.1 ▸ h.2, hadj, rfl, hz⟩
  | b :: l, p, q, h, j, hj, hadj => by
    cases j with
    | zero =>
      simp only [verts, List.getElem_cons_zero] at hadj
      exact ⟨h.1, hadj, rfl, hz⟩
    | succ j =>
      have hj' : j < (verts l b).length := by simp [verts] at hj ⊢; omega
      have hadj' : r ((verts l b)[j]'hj') z = true := by simpa [verts] using hadj
      have := Chain.take_step (l := l) hz h.2.2 j hj' hadj'
      simp only [verts, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
        List.cons_append]
      exact ⟨h.1, h.2.1, this⟩

lemma Chain.take_prefix {r : Fin m → Fin m → Bool} {S : Finset (Fin m)} :
    ∀ {l : List (Fin m)} {p q : Fin m}, Chain r S l p q →
      ∀ j (hj : j < (verts l p).length),
        Chain r S (((verts l p).drop 1).take j) p ((verts l p)[j]'hj)
  | [], p, q, h, j, hj => by
    have : j = 0 := by simp [verts] at hj; omega
    subst this
    simp only [verts, List.drop, List.take_nil, List.getElem_cons_zero]
    exact ⟨rfl, h.1 ▸ h.2⟩
  | b :: l, p, q, h, j, hj => by
    cases j with
    | zero =>
      simp only [verts, List.take_zero, List.getElem_cons_zero]
      exact ⟨rfl, h.1⟩
    | succ j =>
      have hj' : j < (verts l b).length := by simp [verts] at hj ⊢; omega
      have := Chain.take_prefix (l := l) h.2.2 j hj'
      simp only [verts, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
        List.getElem_cons_succ]
      exact ⟨h.1, h.2.1, this⟩


/-- RT inside S avoiding v (as an intermediate or endpoint; endpoints differ from v anyway). -/
def RTv (r : Fin m → Fin m → Bool) (S : Finset (Fin m)) (v : Fin m) (p q : Fin m) : Prop :=
  RT r (S.erase v) p q

/-- Shortening: if a walk repeats a vertex or uses a chord, a strictly shorter walk with the same
endpoints exists. Stated via a minimal-length chain. -/
lemma exists_shortest {r : Fin m → Fin m → Bool} {S : Finset (Fin m)} {p q : Fin m}
    (hp : p ∈ S) (h : RT r S p q) :
    ∃ l, Chain r S l p q ∧ ∀ l', Chain r S l' p q → l.length ≤ l'.length := by
  classical
  have hex : ∃ n, ∃ l, Chain r S l p q ∧ l.length = n := by
    obtain ⟨l, hl⟩ := RT.toChain hp h
    exact ⟨_, l, hl, rfl⟩
  obtain ⟨l, hl, hlen⟩ := Nat.find_spec hex
  refine ⟨l, hl, fun l' hl' ↦ ?_⟩
  have := Nat.find_min' hex ⟨l', hl', rfl⟩
  omega


/-- Reversing a walk (needs symmetry of r). -/
lemma Chain.reverse {r : Fin m → Fin m → Bool} (hsym : ∀ x y, r x y = r y x)
    {S : Finset (Fin m)} :
    ∀ {l : List (Fin m)} {p q : Fin m}, Chain r S l p q →
      ∃ l', Chain r S l' q p ∧ l'.length = l.length ∧ verts l' q = (verts l p).reverse
  | [], p, q, h => ⟨[], ⟨h.1.symm, h.1 ▸ h.2⟩, rfl, by simp [verts, h.1]⟩
  | b :: l, p, q, h => by
    obtain ⟨l', hl', hlen, hrev⟩ := Chain.reverse hsym (l := l) h.2.2
    refine ⟨l' ++ [p], append_chain ⟨Chain.end_mem hl', h.1, ?_⟩ hl', ?_, ?_⟩
    · rw [hsym]; exact h.2.1
    · simp [hlen]
    · have : verts (l' ++ [p]) q = verts l' q ++ [p] := by simp [verts]
      rw [this, hrev]
      simp [verts]

lemma nodup_length_le {S : Finset (Fin m)} {l : List (Fin m)} {p : Fin m}
    (hnd : (verts l p).Nodup) (hmem : ∀ x ∈ verts l p, x ∈ S) : l.length < S.card := by
  have hsub : (verts l p).toFinset ⊆ S := fun x hx ↦ hmem x (List.mem_toFinset.mp hx)
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, verts_length] at hc
  omega

/-- Prepending a vertex adjacent to the start. -/
lemma Chain.cons_front {r : Fin m → Fin m → Bool} {S : Finset (Fin m)} {w p : Fin m}
    {l : List (Fin m)} {q : Fin m} (hw : w ∈ S) (hwp : r w p = true) (h : Chain r S l p q) :
    Chain r S (p :: l) w q := ⟨hw, hwp, h⟩


/-- A walk whose vertices avoid v stays inside S.erase v. -/
lemma Chain.toRT_erase {r : Fin m → Fin m → Bool} {S : Finset (Fin m)} {v : Fin m} :
    ∀ {l : List (Fin m)} {p q : Fin m}, Chain r S l p q → (∀ x ∈ verts l p, x ≠ v) →
      RT r (S.erase v) p q
  | [], p, q, h, hav => by
    rw [h.1]; exact Relation.ReflTransGen.refl
  | b :: l, p, q, h, hav => by
    have hp : p ≠ v := hav p (by simp [verts])
    have hb : b ≠ v := hav b (by simp [verts])
    have hrest : ∀ x ∈ verts l b, x ≠ v := fun x hx ↦ hav x (by simp [verts] at hx ⊢; tauto)
    exact Relation.ReflTransGen.head
      ⟨Finset.mem_erase.mpr ⟨hp, h.1⟩, Finset.mem_erase.mpr ⟨hb, Chain.start_mem (l := l) h.2.2⟩, h.2.1⟩
      (Chain.toRT_erase h.2.2 hrest)

/-- The first visit to v along a walk: prefix before it avoids v and ends next to v. -/
lemma Chain.first_visit {r : Fin m → Fin m → Bool} {S : Finset (Fin m)} {v : Fin m} :
    ∀ {l : List (Fin m)} {p q : Fin m}, Chain r S l p q → p ≠ v → v ∈ verts l p →
      ∃ w, w ≠ v ∧ w ∈ S ∧ r w v = true ∧ RT r (S.erase v) p w
  | [], p, q, h, hp, hv => by
    exfalso
    simp only [verts, List.mem_cons, List.not_mem_nil, or_false] at hv
    exact hp hv.symm
  | b :: l, p, q, h, hp, hv => by
    by_cases hb : b = v
    · subst hb
      exact ⟨p, hp, h.1, h.2.1, Relation.ReflTransGen.refl⟩
    · have hvl : v ∈ verts l b := by
        simp only [verts, List.mem_cons] at hv
        rcases hv with hv | hv
        · exact absurd hv.symm hp
        · simpa [verts] using hv
      obtain ⟨w, hw1, hw2, hw3, hw4⟩ := Chain.first_visit (l := l) h.2.2 hb hvl
      refine ⟨w, hw1, hw2, hw3, Relation.ReflTransGen.head ?_ hw4⟩
      exact ⟨Finset.mem_erase.mpr ⟨hp, h.1⟩,
        Finset.mem_erase.mpr ⟨hb, Chain.start_mem (l := l) h.2.2⟩, h.2.1⟩


lemma RT.trans' {r : Fin m → Fin m → Bool} {S : Finset (Fin m)} {p q t : Fin m}
    (h1 : RT r S p q) (h2 : RT r S q t) : RT r S p t := h1.trans h2

lemma RT.symm' {r : Fin m → Fin m → Bool} (hsym : ∀ x y, r x y = r y x) {S : Finset (Fin m)}
    {p q : Fin m} (h : RT r S p q) : RT r S q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    refine Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, ?_⟩ ih
    rw [hsym]; exact hbc.2.2

/-- Reachability inside T passes to any superset. -/
lemma RT.to_super {r : Fin m → Fin m → Bool} {T : Finset (Fin m)} {p q : Fin m} (h : RT r T p q) :
    ∀ S', T ⊆ S' → RT r S' p q := fun _ hS ↦ RT.mono hS h

/-- If x is joined to y inside S.erase v then inside S. -/
lemma RTv.toRT {r : Fin m → Fin m → Bool} {S : Finset (Fin m)} {v p q : Fin m}
    (h : RT r (S.erase v) p q) : RT r S p q := RT.mono (Finset.erase_subset _ _) h


/-- The endpoint of a longest nodup path in a connected set is not a cut vertex. -/
lemma endpoint_noncut {r : Fin m → Fin m → Bool} (hsym : ∀ x y, r x y = r y x)
    (_hirr : ∀ x, r x x = false) {S : Finset (Fin m)} (hSconn : Conn r S)
    {l : List (Fin m)} {p1 p2 : Fin m} (hl : Chain r S l p1 p2) (hnd : (verts l p1).Nodup)
    (hmax : ∀ (l' : List (Fin m)) (p q : Fin m), Chain r S l' p q → (verts l' p).Nodup →
      l'.length ≤ l.length)
    (hlpos : 1 ≤ l.length) : Conn r (S.erase p1) := by
  classical
  have hp1S : p1 ∈ S := Chain.start_mem hl
  obtain ⟨b, ltail, hlb⟩ : ∃ b ltail, l = b :: ltail := by
    rcases l with _ | ⟨b, lt⟩
    · simp at hlpos
    · exact ⟨b, lt, rfl⟩
  subst hlb
  have hbS : b ∈ S := Chain.start_mem (l := ltail) hl.2.2
  have htail_avoid : ∀ x ∈ verts ltail b, x ≠ p1 := by
    intro x hx hxp
    simp only [verts] at hnd
    rw [List.nodup_cons] at hnd
    apply hnd.1
    rw [← hxp]
    have hx' : x ∈ b :: ltail := by simpa [verts] using hx
    exact hx'
  have htailRT : ∀ x ∈ verts ltail b, RT r (S.erase p1) b x := by
    intro x hx
    obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp hx
    have hpre := Chain.take_prefix (l := ltail) hl.2.2 j hj
    rw [hjx] at hpre
    apply Chain.toRT_erase hpre
    intro y hy hyb
    apply htail_avoid y ?_ hyb
    simp only [verts, List.mem_cons] at hy ⊢
    rcases hy with hy | hy
    · exact Or.inl hy
    · exact Or.inr (List.mem_of_mem_take (by simpa using hy))
  by_contra hnc
  unfold Conn at hnc
  push Not at hnc
  obtain ⟨x, hx, y, hy, hxy⟩ := hnc
  have hsep : ∃ u ∈ S.erase p1, ¬ RT r (S.erase p1) b u := by
    by_cases hbx : RT r (S.erase p1) b x
    · refine ⟨y, hy, fun hby ↦ hxy ?_⟩
      exact RT.trans' (RT.symm' hsym hbx) hby
    · exact ⟨x, hx, hbx⟩
  obtain ⟨u, hu, hbu⟩ := hsep
  have huS : u ∈ S := Finset.mem_of_mem_erase hu
  have hune : u ≠ p1 := Finset.ne_of_mem_erase hu
  obtain ⟨lu, hlu⟩ := RT.toChain huS (hSconn u huS p1 hp1S)
  obtain ⟨w, hw1, hw2, hw3, hw4⟩ := Chain.first_visit hlu hune
    (by
      have := verts_get_last r (S := S) hlu
      rw [← this]
      exact List.getLast_mem _)
  have hwb : ¬ RT r (S.erase p1) b w := by
    intro hbw
    exact hbu (RT.trans' hbw (RT.symm' hsym hw4))
  have hwnotpath : w ∉ verts (b :: ltail) p1 := by
    intro hwp
    simp only [verts, List.mem_cons] at hwp
    rcases hwp with hwp | hwp
    · exact hw1 hwp
    · exact hwb (htailRT w (by simpa [verts] using hwp))
  have hwadj : r w p1 = true := hw3
  have hnew : Chain r S (p1 :: b :: ltail) w p2 := Chain.cons_front hw2 hwadj hl
  have hnewnd : (verts (p1 :: b :: ltail) w).Nodup := by
    simp only [verts, List.nodup_cons] at hnd ⊢
    refine ⟨?_, hnd⟩
    intro hmem
    apply hwnotpath
    simpa [verts] using hmem
  have := hmax (p1 :: b :: ltail) w p2 hnew hnewnd
  simp at this


/-- A shortest chain is an induced path: it has no repeated vertex and no chord
(needs r irreflexive, so that consecutive repeats are impossible). -/
lemma shortest_induced {r : Fin m → Fin m → Bool} (hirr : ∀ x, r x x = false)
    {S : Finset (Fin m)} {l : List (Fin m)}
    {p q : Fin m} (hl : Chain r S l p q)
    (hmin : ∀ l', Chain r S l' p q → l.length ≤ l'.length) :
    (verts l p).Nodup ∧
    ∀ i j (hi : i < (verts l p).length) (hj : j < (verts l p).length), i + 1 < j →
      r ((verts l p)[i]'hi) ((verts l p)[j]'hj) = false := by
  have hL := verts_length l p
  have shortcut : ∀ i j (hi : i < (verts l p).length) (hj : j < (verts l p).length),
      i < j → (r ((verts l p)[i]'hi) ((verts l p)[j]'hj) = true ∨
        (verts l p)[i]'hi = (verts l p)[j]'hj) → j ≤ i + 1 := by
    intro i j hi hj hij hor
    by_contra hcon
    push Not at hcon
    have hpre : Chain r S (((verts l p).drop 1).take i) p ((verts l p)[i]'hi) :=
      Chain.take_prefix hl i hi
    have hsuf : Chain r S ((verts l p).drop (j + 1)) ((verts l p)[j]'hj) q :=
      Chain.drop hl j hj
    have hshort : ∃ l', Chain r S l' p q ∧ l'.length < l.length := by
      rcases hor with hadj | heq
      · have hz : (verts l p)[j]'hj ∈ S := Chain.verts_mem hl _ (List.getElem_mem hj)
        have hstep : Chain r S (((verts l p).drop 1).take i ++ [(verts l p)[j]'hj]) p
            ((verts l p)[j]'hj) := Chain.take_step hz hl i hi hadj
        refine ⟨(((verts l p).drop 1).take i ++ [(verts l p)[j]'hj]) ++
          (verts l p).drop (j + 1), append_chain_list hstep hsuf, ?_⟩
        simp only [List.length_append, List.length_drop, List.length_take, List.length_cons,
          List.length_nil]
        omega
      · refine ⟨(((verts l p).drop 1).take i) ++ (verts l p).drop (j + 1), ?_, ?_⟩
        · rw [heq] at hpre
          exact append_chain_list hpre hsuf
        · simp only [List.length_append, List.length_drop, List.length_take]
          omega
    obtain ⟨l', hl', hlt⟩ := hshort
    have := hmin l' hl'
    omega
  -- a repeat with j = i + 1 forces a loop
  have consec : ∀ i j (hi : i < (verts l p).length) (hj : j < (verts l p).length),
      j = i + 1 → (verts l p)[i]'hi = (verts l p)[j]'hj → False := by
    intro i j hi hj hji heq
    subst hji
    have hadj := Chain.adj_get hl i (by omega)
    rw [← heq, hirr] at hadj
    simp at hadj
  constructor
  · rw [List.nodup_iff_injective_getElem]
    intro i j hij
    by_contra hne
    have hne' : i.1 ≠ j.1 := fun e ↦ hne (Fin.ext e)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hle := shortcut i.1 j.1 i.2 j.2 hlt (Or.inr hij)
      exact consec i.1 j.1 i.2 j.2 (by omega) hij
    · have hle := shortcut j.1 i.1 j.2 i.2 hgt (Or.inr hij.symm)
      exact consec j.1 i.1 j.2 i.2 (by omega) hij.symm
  · intro i j hi hj hij
    by_cases he : r ((verts l p)[i]'hi) ((verts l p)[j]'hj) = true
    · have := shortcut i j hi hj (by omega) (Or.inl he)
      omega
    · simpa using he


/-! ### Main theorem -/

/-- S is a nonempty h-connected subset of C whose h-neighbourhood covers Ω. -/
def Good (h : Fin m → Fin m → Bool) (Ω C S : Finset (Fin m)) : Prop :=
  S ⊆ C ∧ S.Nonempty ∧ Conn h S ∧ ∀ x ∈ Ω, ∃ c ∈ S, h c x = true

/-- Minimality of S: a non-cut vertex v of S has a private Ω-vertex x whose only h-neighbour in S is v. -/
lemma private_neighbour {h : Fin m → Fin m → Bool} {Ω C S : Finset (Fin m)}
    (hSC : S ⊆ C) (_hdisj : Disjoint Ω C) (hS2 : 2 ≤ S.card)
    (hScov : ∀ x ∈ Ω, ∃ c ∈ S, h c x = true)
    (hSmin : ∀ T, Good h Ω C T → S.card ≤ T.card)
    {v : Fin m} (hv : v ∈ S) (hnc : Conn h (S.erase v)) :
    ∃ x ∈ Ω, h v x = true ∧ ∀ c ∈ S, h c x = true → c = v := by
  have hcard : (S.erase v).card < S.card := Finset.card_erase_lt_of_mem hv
  have hne : (S.erase v).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hv]; omega
  have hnotgood : ¬ (∀ x ∈ Ω, ∃ c ∈ S.erase v, h c x = true) := by
    intro hcov
    have := hSmin (S.erase v) ⟨(Finset.erase_subset _ _).trans hSC, hne, hnc, hcov⟩
    omega
  push Not at hnotgood
  obtain ⟨x, hxΩ, hx⟩ := hnotgood
  obtain ⟨c, hcS, hcx⟩ := hScov x hxΩ
  have hcv : c = v := by
    by_contra hne'
    exact hx c (Finset.mem_erase.mpr ⟨hne', hcS⟩) hcx
  subst hcv
  refine ⟨x, hxΩ, hcx, fun d hd hdc ↦ ?_⟩
  by_contra hdv
  exact hx d (Finset.mem_erase.mpr ⟨hdv, hd⟩) hdc

theorem chordal_full_component :
  ∀ (m : ℕ) (a h : Fin m → Fin m → Bool), (∀ x y : Fin m, a x y = a y x) → (∀ x : Fin m, a x x = false) → (∀ x y : Fin m, h x y = h y x) → (∀ x : Fin m, h x x = false) → (∀ x y : Fin m, a x y = true → h x y = true) → (∀ k : ℕ, ¬ ∃ c : Fin (k + 4) → Fin m, Function.Injective c ∧ ∀ i j : Fin (k + 4), (h (c i) (c j) = true ↔ ((i.1 + 1) % (k + 4) = j.1 ∨ (j.1 + 1) % (k + 4) = i.1))) → ∀ (Ω C : Finset (Fin m)), Disjoint Ω C → C.Nonempty → (∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y → h x y = true) → (∀ v : Fin m, v ∉ Ω → ∃ x ∈ Ω, h v x = false) → (∀ p ∈ C, ∀ q ∈ C, Relation.ReflTransGen (fun r s : Fin m ↦ r ∈ C ∧ s ∈ C ∧ a r s = true) p q) → ¬ (∀ x ∈ Ω, ∃ c ∈ C, a c x = true) := by
  intro m a h _ _ hsym hirr hah hchord Ω C hdisj hCne hclique hmax hconn hfull
  -- C itself is good
  have hgoodC : Good h Ω C C := by
    refine ⟨Finset.Subset.refl _, hCne, ?_, ?_⟩
    · intro p hp q hq
      exact RT.mono_rel hah (hconn p hp q hq)
    · intro x hx
      obtain ⟨c, hc, hac⟩ := hfull x hx
      exact ⟨c, hc, hah _ _ hac⟩
  classical
  -- a good set of least cardinality
  obtain ⟨S, hSgood, hSmin⟩ : ∃ S, Good h Ω C S ∧ ∀ T, Good h Ω C T → S.card ≤ T.card := by
    have hne : (Finset.univ.filter (fun S : Finset (Fin m) ↦ Good h Ω C S)).Nonempty :=
      ⟨C, by simp [hgoodC]⟩
    obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image _ Finset.card hne
    refine ⟨S, (Finset.mem_filter.mp hS).2, fun T hT ↦ hmin T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)⟩
  obtain ⟨hSC, hSne, hSconn, hScov⟩ := hSgood

  -- S is not a singleton
  have hS2 : 2 ≤ S.card := by
    by_contra hlt
    push Not at hlt
    have hcard1 : S.card = 1 := by have := Finset.card_pos.mpr hSne; omega
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard1
    have hvS : v ∈ S := by rw [hv]; exact Finset.mem_singleton_self v
    have hvC : v ∈ C := hSC hvS
    have hvΩ : v ∉ Ω := Finset.disjoint_right.mp hdisj hvC
    obtain ⟨x, hxΩ, hvx⟩ := hmax v hvΩ
    obtain ⟨c, hcS, hcx⟩ := hScov x hxΩ
    rw [hv, Finset.mem_singleton] at hcS
    subst hcS
    rw [hvx] at hcx
    exact Bool.false_ne_true hcx

  -- a longest induced path in S (as a chain of maximal length among nodup chains)
  -- existence of some chain of length ≥ 1
  obtain ⟨u0, hu0⟩ := hSne
  have hS2' : ∃ w ∈ S, w ≠ u0 := by
    by_contra hcon
    push Not at hcon
    have : S = {u0} := by
      ext y; simp only [Finset.mem_singleton]
      exact ⟨fun hy ↦ hcon y hy, fun hy ↦ hy ▸ hu0⟩
    rw [this, Finset.card_singleton] at hS2
    omega
  obtain ⟨w0, hw0, hw0ne⟩ := hS2'

  -- longest nodup walks inside S
  classical
  let P : ℕ → Prop := fun n ↦ ∃ (l : List (Fin m)) (p q : Fin m),
    Chain h S l p q ∧ (verts l p).Nodup ∧ l.length = n
  have hPb : ∀ n, P n → n < S.card := by
    rintro n ⟨l, p, q, hl, hnd, rfl⟩
    exact nodup_length_le hnd (Chain.verts_mem hl)
  have hP0 : P 0 := ⟨[], u0, u0, ⟨rfl, hu0⟩, by simp [verts], rfl⟩
  -- maximal length
  let N := Nat.findGreatest P (S.card)
  have hPN : P N := Nat.findGreatest_spec (P := P) (Nat.zero_le _) hP0
  have hNmax : ∀ n, P n → n ≤ N := by
    intro n hn
    exact Nat.le_findGreatest (le_of_lt (hPb n hn)) hn
  obtain ⟨l, p1, p2, hl, hnd, hlN⟩ := hPN
  have hNpos : 1 ≤ N := by
    -- shortest walk from u0 to w0 gives a nodup walk of length ≥ 1
    obtain ⟨ls, hls, hlsmin⟩ := exists_shortest hu0 (hSconn u0 hu0 w0 hw0)
    have hnd' := (shortest_induced hirr hls hlsmin).1
    have hlen1 : 1 ≤ ls.length := by
      rcases ls with _ | ⟨b, ls⟩
      · exact absurd hls.1 hw0ne.symm
      · simp
    have := hNmax ls.length ⟨ls, u0, w0, hls, hnd', rfl⟩
    omega

  have hmaxpath : ∀ (l' : List (Fin m)) (p q : Fin m), Chain h S l' p q → (verts l' p).Nodup →
      l'.length ≤ l.length := by
    intro l' p q h1 h2
    have := hNmax l'.length ⟨l', p, q, h1, h2, rfl⟩
    omega
  have hlpos : 1 ≤ l.length := by omega
  have hnc1 : Conn h (S.erase p1) := endpoint_noncut hsym hirr hSconn hl hnd hmaxpath hlpos
  obtain ⟨lr, hlr, hlrlen, hlrmem⟩ := Chain.reverse hsym hl
  have hndr : (verts lr p2).Nodup := by
    rw [hlrmem]
    exact List.nodup_reverse.mpr hnd
  have hmaxpathr : ∀ (l' : List (Fin m)) (p q : Fin m), Chain h S l' p q → (verts l' p).Nodup →
      l'.length ≤ lr.length := by
    intro l' p q h1 h2
    rw [hlrlen]
    exact hmaxpath l' p q h1 h2
  have hnc2 : Conn h (S.erase p2) :=
    endpoint_noncut hsym hirr hSconn hlr hndr hmaxpathr (by rw [hlrlen]; exact hlpos)
  have hp1nep2 : p1 ≠ p2 := by
    intro he
    have hlast := verts_get_last h (S := S) hl
    have hlen := verts_length l p1
    have h0 : (verts l p1)[0]'(by simp [verts]) = p1 := verts_head _ _
    have hidx : (verts l p1).length - 1 < (verts l p1).length := by omega
    have hlast' : (verts l p1)[(verts l p1).length - 1]'hidx = p2 := by
      rw [← hlast]; exact (List.getLast_eq_getElem _).symm
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have hfe := @hinj ⟨0, by simp [verts]⟩ ⟨(verts l p1).length - 1, hidx⟩ (by
      exact h0.trans (he.trans hlast'.symm))
    have := congrArg Fin.val hfe
    simp at this
    omega

  have hp1S : p1 ∈ S := Chain.start_mem hl
  have hp2S : p2 ∈ S := Chain.end_mem hl
  obtain ⟨x1, hx1Ω, hv1x1, hpriv1⟩ :=
    private_neighbour hSC hdisj hS2 hScov hSmin hp1S hnc1
  obtain ⟨x2, hx2Ω, hv2x2, hpriv2⟩ :=
    private_neighbour hSC hdisj hS2 hScov hSmin hp2S hnc2
  have hx1S : x1 ∉ S := fun hh ↦ Finset.disjoint_left.mp hdisj hx1Ω (hSC hh)
  have hx2S : x2 ∉ S := fun hh ↦ Finset.disjoint_left.mp hdisj hx2Ω (hSC hh)
  have hx1x2 : x1 ≠ x2 := by
    intro he
    subst he
    exact hp1nep2 (hpriv2 p1 hp1S hv1x1)
  have hx12 : h x1 x2 = true := hclique x1 hx1Ω x2 hx2Ω hx1x2

  -- shortest h-path p2 -> p1 inside S
  obtain ⟨ls, hls, hlsmin⟩ := exists_shortest hp2S (hSconn p2 hp2S p1 hp1S)
  obtain ⟨hlsnd, hlsind⟩ := shortest_induced hirr hls hlsmin
  have hn1 : 1 ≤ ls.length := by
    rcases ls with _ | ⟨bb, ls'⟩
    · exact absurd hls.1.symm hp1nep2
    · simp
  set n := ls.length with hn
  have hVL : (verts ls p2).length = n + 1 := verts_length ls p2
  have hV0 : ∀ (h0 : 0 < (verts ls p2).length), (verts ls p2)[0]'h0 = p2 := fun h0 ↦ verts_head _ _
  have hVn : ∀ (h0 : n < (verts ls p2).length), (verts ls p2)[n]'h0 = p1 := by
    intro h0
    have hlast := verts_get_last h (S := S) hls
    have hlast' : (verts ls p2)[(verts ls p2).length - 1]'(by omega) = p1 := by
      rw [← hlast]; exact (List.getLast_eq_getElem _).symm
    convert hlast' using 2
    omega
  have hVS : ∀ x ∈ verts ls p2, x ∈ S := Chain.verts_mem hls
  -- the cycle of length k + 4 = n + 3
  let k := n - 1
  have hk : k + 1 = n := by omega
  let c : Fin (k + 4) → Fin m := fun i ↦
    if i.1 = 0 then p1
    else if i.1 = 1 then x1
    else if i.1 = 2 then x2
    else (verts ls p2)[i.1 - 3]'(by omega)
  have hc0 : ∀ (i : Fin (k + 4)), i.1 = 0 → c i = p1 := by
    intro i hi; dsimp only [c]; rw [ite_eq_left hi]
  have hc1 : ∀ (i : Fin (k + 4)), i.1 = 1 → c i = x1 := by
    intro i hi; dsimp only [c]; rw [ite_eq_right (by omega), ite_eq_left hi]
  have hc2 : ∀ (i : Fin (k + 4)), i.1 = 2 → c i = x2 := by
    intro i hi; dsimp only [c]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hi]
  have hc3 : ∀ (i : Fin (k + 4)) (hi : 3 ≤ i.1) (hh : i.1 - 3 < (verts ls p2).length),
      c i = (verts ls p2)[i.1 - 3]'hh := by
    intro i hi hh
    dsimp only [c]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hc_in_S : ∀ (i : Fin (k + 4)), 3 ≤ i.1 → c i ∈ S := by
    intro i hi
    have hh : i.1 - 3 < (verts ls p2).length := by omega
    rw [hc3 i hi hh]
    exact hVS _ (List.getElem_mem hh)
  have hlsinj := List.nodup_iff_injective_getElem.mp hlsnd
  have hc_ne_p1 : ∀ (i : Fin (k + 4)), 3 ≤ i.1 → c i ≠ p1 := by
    intro i hi heq
    have hh : i.1 - 3 < (verts ls p2).length := by omega
    have hhn : n < (verts ls p2).length := by omega
    rw [hc3 i hi hh, ← hVn hhn] at heq
    have := congrArg Fin.val (@hlsinj ⟨i.1 - 3, hh⟩ ⟨n, hhn⟩ heq)
    simp at this
    omega
  have hc_ne_p2 : ∀ (i : Fin (k + 4)), 4 ≤ i.1 → c i ≠ p2 := by
    intro i hi heq
    have hh : i.1 - 3 < (verts ls p2).length := by omega
    have hh0 : 0 < (verts ls p2).length := by omega
    rw [hc3 i (by omega) hh, ← hV0 hh0] at heq
    have := congrArg Fin.val (@hlsinj ⟨i.1 - 3, hh⟩ ⟨0, hh0⟩ heq)
    simp at this
    omega
  have hcinj : Function.Injective c := by
    have haux : ∀ (i j : Fin (k + 4)), i.1 ≤ j.1 → c i = c j → i = j := by
      intro i j hle hij
      by_cases hi0 : i.1 = 0
      · rw [hc0 i hi0] at hij
        by_cases hj0 : j.1 = 0
        · exact Fin.ext (by omega)
        · by_cases hj1 : j.1 = 1
          · rw [hc1 j hj1] at hij; exact absurd (hij ▸ hp1S) hx1S
          · by_cases hj2 : j.1 = 2
            · rw [hc2 j hj2] at hij; exact absurd (hij ▸ hp1S) hx2S
            · exact absurd hij.symm (hc_ne_p1 j (by omega))
      · by_cases hi1 : i.1 = 1
        · rw [hc1 i hi1] at hij
          by_cases hj1 : j.1 = 1
          · exact Fin.ext (by omega)
          · by_cases hj2 : j.1 = 2
            · rw [hc2 j hj2] at hij; exact absurd hij hx1x2
            · exact absurd (hij ▸ hc_in_S j (by omega)) hx1S
        · by_cases hi2 : i.1 = 2
          · rw [hc2 i hi2] at hij
            by_cases hj2 : j.1 = 2
            · exact Fin.ext (by omega)
            · exact absurd (hij ▸ hc_in_S j (by omega)) hx2S
          · have hi3 : 3 ≤ i.1 := by omega
            have hj3 : 3 ≤ j.1 := by omega
            have hhi : i.1 - 3 < (verts ls p2).length := by omega
            have hhj : j.1 - 3 < (verts ls p2).length := by omega
            rw [hc3 i hi3 hhi, hc3 j hj3 hhj] at hij
            have := congrArg Fin.val (@hlsinj ⟨i.1 - 3, hhi⟩ ⟨j.1 - 3, hhj⟩ hij)
            simp at this
            exact Fin.ext (by omega)
    intro i j hij
    rcases le_total i.1 j.1 with hle | hle
    · exact haux i j hle hij
    · exact (haux j i hle hij.symm).symm
  have hadj_le : ∀ (i j : Fin (k + 4)), i.1 ≤ j.1 →
      (h (c i) (c j) = true ↔ ((i.1 + 1) % (k + 4) = j.1 ∨ (j.1 + 1) % (k + 4) = i.1)) := by
    intro i j hle
    by_cases heq : i.1 = j.1
    · have hij : i = j := Fin.ext heq
      subst hij
      have hmod : (i.1 + 1) % (k + 4) ≠ i.1 := by
        by_cases hlt : i.1 + 1 < k + 4
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have : i.1 + 1 = k + 4 := by omega
          rw [this, Nat.mod_self]; omega
      simp [hirr, hmod]
    · have hlt : i.1 < j.1 := by omega
      by_cases hi0 : i.1 = 0
      · rw [hc0 i hi0]
        by_cases hj1 : j.1 = 1
        · rw [hc1 j hj1]
          have hmod : (i.1 + 1) % (k + 4) = j.1 := by
            rw [hi0, hj1, Nat.mod_eq_of_lt (by omega)]
          simp [hv1x1, hmod]
        · by_cases hj2 : j.1 = 2
          · rw [hc2 j hj2]
            have hfalse : h p1 x2 = false := by
              cases hpx : h p1 x2
              · rfl
              · exact absurd (hpriv2 p1 hp1S hpx) hp1nep2
            have hm1 : (i.1 + 1) % (k + 4) ≠ j.1 := by
              rw [hi0, hj2, Nat.mod_eq_of_lt (by omega)]; omega
            have hm2 : (j.1 + 1) % (k + 4) ≠ i.1 := by
              rw [hi0, hj2, Nat.mod_eq_of_lt (by omega)]; omega
            simp [hfalse, hm1, hm2]
          · have hj3 : 3 ≤ j.1 := by omega
            have hhj : j.1 - 3 < (verts ls p2).length := by omega
            have hhn : n < (verts ls p2).length := by omega
            rw [hc3 j hj3 hhj]
            by_cases hjlast : j.1 = k + 3
            · have hstep : h ((verts ls p2)[j.1 - 3]'hhj) ((verts ls p2)[n]'hhn) = true := by
                have h1 : j.1 - 3 + 1 = n := by omega
                have h2 := Chain.adj_get hls (j.1 - 3) (by omega)
                convert h2 using 2
                · simp [h1]
              rw [hVn hhn] at hstep
              rw [hsym p1]
              have hmod : (j.1 + 1) % (k + 4) = i.1 := by
                rw [hi0, hjlast, Nat.mod_self]
              simp [hstep, hmod]
            · have hind : h ((verts ls p2)[j.1 - 3]'hhj) ((verts ls p2)[n]'hhn) = false :=
                hlsind (j.1 - 3) n hhj hhn (by omega)
              rw [hVn hhn] at hind
              rw [hsym p1]
              have hm1 : (i.1 + 1) % (k + 4) ≠ j.1 := by
                rw [hi0, Nat.mod_eq_of_lt (by omega)]; omega
              have hm2 : (j.1 + 1) % (k + 4) ≠ i.1 := by
                rw [hi0, Nat.mod_eq_of_lt (by omega)]; omega
              simp [hind, hm1, hm2]
      · by_cases hi1 : i.1 = 1
        · rw [hc1 i hi1]
          by_cases hj2 : j.1 = 2
          · rw [hc2 j hj2]
            have hmod : (i.1 + 1) % (k + 4) = j.1 := by
              rw [hi1, hj2, Nat.mod_eq_of_lt (by omega)]
            simp [hx12, hmod]
          · have hj3 : 3 ≤ j.1 := by omega
            have hfalse : h x1 (c j) = false := by
              rw [hsym]
              cases hcx : h (c j) x1
              · rfl
              · exact absurd (hpriv1 (c j) (hc_in_S j hj3) hcx) (hc_ne_p1 j hj3)
            have hm1 : (i.1 + 1) % (k + 4) ≠ j.1 := by
              rw [hi1, Nat.mod_eq_of_lt (by omega)]; omega
            have hm2 : (j.1 + 1) % (k + 4) ≠ i.1 := by
              by_cases hlt2 : j.1 + 1 < k + 4
              · rw [Nat.mod_eq_of_lt hlt2]; omega
              · have : j.1 + 1 = k + 4 := by omega
                rw [this, Nat.mod_self]; omega
            simp [hfalse, hm1, hm2]
        · by_cases hi2 : i.1 = 2
          · rw [hc2 i hi2]
            by_cases hj3 : j.1 = 3
            · have hhj : j.1 - 3 < (verts ls p2).length := by omega
              rw [hc3 j (by omega) hhj]
              have hv0 : (verts ls p2)[j.1 - 3]'hhj = p2 := by
                have h0 : j.1 - 3 = 0 := by omega
                convert hV0 (by omega)
              rw [hv0, hsym]
              have hmod : (i.1 + 1) % (k + 4) = j.1 := by
                rw [hi2, hj3, Nat.mod_eq_of_lt (by omega)]
              simp [hv2x2, hmod]
            · have hj4 : 4 ≤ j.1 := by omega
              have hfalse : h x2 (c j) = false := by
                rw [hsym]
                cases hcx : h (c j) x2
                · rfl
                · exact absurd (hpriv2 (c j) (hc_in_S j (by omega)) hcx) (hc_ne_p2 j hj4)
              have hm1 : (i.1 + 1) % (k + 4) ≠ j.1 := by
                rw [hi2, Nat.mod_eq_of_lt (by omega)]; omega
              have hm2 : (j.1 + 1) % (k + 4) ≠ i.1 := by
                by_cases hlt2 : j.1 + 1 < k + 4
                · rw [Nat.mod_eq_of_lt hlt2]; omega
                · have : j.1 + 1 = k + 4 := by omega
                  rw [this, Nat.mod_self]; omega
              simp [hfalse, hm1, hm2]
          · have hi3 : 3 ≤ i.1 := by omega
            have hj3 : 3 ≤ j.1 := by omega
            have hhi : i.1 - 3 < (verts ls p2).length := by omega
            have hhj : j.1 - 3 < (verts ls p2).length := by omega
            rw [hc3 i hi3 hhi, hc3 j hj3 hhj]
            by_cases hconsec : j.1 = i.1 + 1
            · have hstep : h ((verts ls p2)[i.1 - 3]'hhi) ((verts ls p2)[j.1 - 3]'hhj) = true := by
                have h1 : i.1 - 3 + 1 = j.1 - 3 := by omega
                have h2 := Chain.adj_get hls (i.1 - 3) (by omega)
                convert h2 using 2
                · simp [h1]
              have hmod : (i.1 + 1) % (k + 4) = j.1 := by
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              simp [hstep, hmod]
            · have hind : h ((verts ls p2)[i.1 - 3]'hhi) ((verts ls p2)[j.1 - 3]'hhj) = false :=
                hlsind (i.1 - 3) (j.1 - 3) hhi hhj (by omega)
              have hm1 : (i.1 + 1) % (k + 4) ≠ j.1 := by
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              have hm2 : (j.1 + 1) % (k + 4) ≠ i.1 := by
                by_cases hlt2 : j.1 + 1 < k + 4
                · rw [Nat.mod_eq_of_lt hlt2]; omega
                · have : j.1 + 1 = k + 4 := by omega
                  rw [this, Nat.mod_self]; omega
              simp [hind, hm1, hm2]
  have hadj : ∀ i j : Fin (k + 4),
      h (c i) (c j) = true ↔ ((i.1 + 1) % (k + 4) = j.1 ∨ (j.1 + 1) % (k + 4) = i.1) := by
    intro i j
    rcases le_total i.1 j.1 with hle | hle
    · exact hadj_le i j hle
    · rw [hsym, hadj_le j i hle, or_comm]
  exact hchord k ⟨c, hcinj, hadj⟩

lemma chain_length_le {r : Fin m → Fin m → Bool} {S : Finset (Fin m)} (hirr : ∀ x, r x x = false)
    {l : List (Fin m)} {p q : Fin m} (hl : Chain r S l p q)
    (hmin : ∀ l', Chain r S l' p q → l.length ≤ l'.length) : l.length ≤ S.card := by
  have hnd := (shortest_induced hirr hl hmin).1
  have hsub : (verts l p).toFinset ⊆ S := by
    intro x hx
    exact Chain.verts_mem hl x (List.mem_toFinset.mp hx)
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, verts_length] at hc
  omega

end ChordalFullComponent

#print axioms ChordalFullComponent.chordal_full_component
