import Mathlib
/-!
# BoxClosure: the row/column Galois connection of a 0/1 free table (generic)

For any relation free : α → β → Bool on finite types, cols S (columns free on every row of S)
and rowsOf C (rows free on every column of C) form an antitone Galois connection. A box R is
*closed* when every row free on all of cols R already lies in R (the "maximal box" hypothesis
of the og-61263ad7efcd / 8afc86b894be cover rows). This brick gives the reusable facts:
antitonicity, the Galois iff, closure ⇔ rowsOf (cols R) = R, and the containment criterion
T ⊆ R ↔ cols R ⊆ cols T for a closed R. It proves no hub row by itself.

Created with AI assistance (hunt/2026-12-20-1037, Celestia).
-/

namespace BoxClosure

variable {α β : Type*} [Fintype α] [Fintype β]
  (free : α → β → Bool)

def cols (S : Finset α) : Finset β := Finset.univ.filter fun y => ∀ x ∈ S, free x y = true

def rowsOf (C : Finset β) : Finset α := Finset.univ.filter fun x => ∀ y ∈ C, free x y = true

def Closed (R : Finset α) : Prop := ∀ x, (∀ y ∈ cols free R, free x y = true) → x ∈ R

theorem mem_cols {S : Finset α} {y : β} : y ∈ cols free S ↔ ∀ x ∈ S, free x y = true := by
  simp [cols]

theorem mem_rowsOf {C : Finset β} {x : α} : x ∈ rowsOf free C ↔ ∀ y ∈ C, free x y = true := by
  simp [rowsOf]

theorem cols_antitone {S T : Finset α} (h : S ⊆ T) : cols free T ⊆ cols free S := by
  intro y hy
  rw [mem_cols] at hy ⊢
  exact fun x hx => hy x (h hx)

theorem rowsOf_antitone {C D : Finset β} (h : C ⊆ D) : rowsOf free D ⊆ rowsOf free C := by
  intro x hx
  rw [mem_rowsOf] at hx ⊢
  exact fun y hy => hx y (h hy)

/-- The Galois connection: S ⊆ rowsOf C ↔ C ⊆ cols S. -/
theorem subset_rowsOf_iff {S : Finset α} {C : Finset β} :
    S ⊆ rowsOf free C ↔ C ⊆ cols free S := by
  constructor
  · intro h y hy
    rw [mem_cols]
    intro x hx
    exact (mem_rowsOf free).1 (h hx) y hy
  · intro h x hx
    rw [mem_rowsOf]
    intro y hy
    exact (mem_cols free).1 (h hy) x hx

theorem le_rowsOf_cols (S : Finset α) : S ⊆ rowsOf free (cols free S) :=
  (subset_rowsOf_iff free).2 subset_rfl

theorem closed_iff (R : Finset α) : Closed free R ↔ rowsOf free (cols free R) = R := by
  constructor
  · intro h
    apply Finset.Subset.antisymm _ (le_rowsOf_cols free R)
    intro x hx
    exact h x ((mem_rowsOf free).1 hx)
  · intro h x hx
    rw [← h]
    exact (mem_rowsOf free).2 hx

/-- Containment criterion for a closed box: T ⊆ R ↔ cols R ⊆ cols T. -/
theorem subset_closed_iff {R T : Finset α} (hR : Closed free R) :
    T ⊆ R ↔ cols free R ⊆ cols free T := by
  constructor
  · exact cols_antitone free
  · intro h x hx
    apply hR x
    intro y hy
    exact (mem_cols free).1 (h hy) x hx

/-- Two closed boxes with the same columns are equal. -/
theorem closed_eq_of_cols_eq {R T : Finset α} (hR : Closed free R) (hT : Closed free T)
    (h : cols free R = cols free T) : R = T :=
  Finset.Subset.antisymm ((subset_closed_iff free hT).2 h.ge) ((subset_closed_iff free hR).2 h.le)

end BoxClosure

#print axioms BoxClosure.subset_closed_iff
#print axioms BoxClosure.closed_eq_of_cols_eq
