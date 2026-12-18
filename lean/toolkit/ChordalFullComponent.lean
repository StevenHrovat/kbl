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
  | [], p, h => ⟨h.1 ▸ hbc.1, h.1 ▸ hbc.2.2, rfl, hbc.2.1⟩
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

end ChordalFullComponent
