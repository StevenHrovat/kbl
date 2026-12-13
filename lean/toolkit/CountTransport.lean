import Mathlib

/-!
# CountTransport: moving a filtered count along a numbering onto a disjoint union

Created with AI assistance (council run-0909, pnp/2026-12-13-0910, Entropy).

Need evidence [R]: pnp row 404f6d30d566 (og show 09:11 CET, owner sub-ne-k, parent fbf5bc460390): "Transport the two
disjoint retained families to numbered rows. For any two observations on a row, count a prescribed joint atom by adding
the two filtered counts." Its sibling d4fbe07045da (same parent) lifts such counts by m^15. The row's own statement is
`row_404f6d30d566` below, proved from the general brick.

English: if `r` numbers the elements of `A ∪ B` (injective, onto `A ∪ B`), with `A` and `B` disjoint, then for any
predicate `P` the number of indices `i` with `P (r i)` equals the count of `P` on `A` plus the count on `B`.

DMP frame: COUNT 3 moves (transport by image, injective image keeps the card, disjoint union adds). WHY-LINKS: the
image of the index filter under `r` is `(A ∪ B).filter P`. TICKS: `card_image_of_injective`, `filter_union`,
`card_union_of_disjoint`. BREAK: `break_not_injective` (two indices on one word double-count) and `break_not_disjoint`
(a shared word is counted twice on the right).
-/

namespace CountTransport

open Finset

/-- The brick: a filtered count over a numbering of a disjoint union splits into the two filtered counts. -/
theorem card_filter_numbering {ι β : Type*} [Fintype ι] [DecidableEq β]
    (A B : Finset β) (r : ι → β) (hdis : Disjoint A B) (hr : Function.Injective r)
    (honto : ∀ x, (∃ i, r i = x) ↔ x ∈ A ∨ x ∈ B) (P : β → Prop) [DecidablePred P] :
    (univ.filter fun i => P (r i)).card = (A.filter P).card + (B.filter P).card := by
  have himg : (univ.filter fun i => P (r i)).image r = (A ∪ B).filter P := by
    ext x
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(honto _).1 ⟨i, rfl⟩, hi⟩
    · rintro ⟨hx, hP⟩
      obtain ⟨i, rfl⟩ := (honto x).2 hx
      exact ⟨i, hP, rfl⟩
  rw [← card_image_of_injective _ hr, himg, filter_union]
  exact card_union_of_disjoint (disjoint_filter_filter hdis)

/-- With `P` always true: the numbering has exactly `|A| + |B|` indices. -/
theorem card_numbering {ι β : Type*} [Fintype ι] [DecidableEq β]
    (A B : Finset β) (r : ι → β) (hdis : Disjoint A B) (hr : Function.Injective r)
    (honto : ∀ x, (∃ i, r i = x) ↔ x ∈ A ∨ x ∈ B) :
    Fintype.card ι = A.card + B.card := by
  have h := card_filter_numbering A B r hdis hr honto (fun _ => True)
  simpa using h

/-- Row 404f6d30d566, its statement byte for byte, from the brick. -/
theorem row_404f6d30d566 : ∀ (N n q : ℕ) (A B : Finset (Fin n → Fin q)) (r : Fin N → Fin n → Fin q), (∀ x, x ∈ A → x ∈ B → False) → (∀ i j, r i = r j → i = j) → (∀ x, (∃ i, r i = x) ↔ x ∈ A ∨ x ∈ B) → ∀ (f g : (Fin n → Fin q) → Fin q) (a b : Fin q), (Finset.univ.filter fun i => f (r i) = a ∧ g (r i) = b).card = (A.filter fun x => f x = a ∧ g x = b).card + (B.filter fun x => f x = a ∧ g x = b).card := by
  intro N n q A B r hdis hinj honto f g a b
  exact card_filter_numbering A B r (disjoint_left.2 fun x hA hB => hdis x hA hB)
    (fun i j h => hinj i j h) honto (fun x => f x = a ∧ g x = b)

/-- Break 1: without injectivity the count over indices can exceed the right side
(two indices on the one word of `A = {0}`, `B = ∅`). -/
theorem break_not_injective :
    ¬ ((univ.filter fun _ : Fin 2 => True).card
        = (({0} : Finset ℕ).filter fun _ => True).card + ((∅ : Finset ℕ).filter fun _ => True).card) := by
  decide

/-- Break 2: without disjointness the right side double-counts a shared word
(`A = B = {0}`, one index). -/
theorem break_not_disjoint :
    ¬ ((univ.filter fun _ : Fin 1 => True).card
        = (({0} : Finset ℕ).filter fun _ => True).card + (({0} : Finset ℕ).filter fun _ => True).card) := by
  decide

end CountTransport
