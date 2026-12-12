import Mathlib

/-! DisjointWitness: three disjoint witness triples force three errors, and the frozen-gate count of the four unary
maps (council hunt/2026-12-12-2315, run-2314, Entropy). Created with AI assistance.
Need evidence [R]: pnp row 92d1e6a2d48e (FEEDS: "using disjoint triples of entries over every field") and pnp row
56f77e2bfc7c (Nechiporuk subfunction piece). Each `t_<id>` is that row's statement, unchanged. The empty namespace
block below exists only so the 56f77e2bfc7c statement's own `open PEqualNP.Library in` parses with Mathlib alone
(council Lesson 65); it declares nothing. -/

/- Pre-solve for pnp row 92d1e6a2d48e (council run-2314, hunt/2026-12-12-2315). Created with AI assistance.
English: for the 3x3 matrix with zero diagonal and ones elsewhere, over any field, every rank-one product u v^T
differs from it in at least three entries.
DMP frame (COUNT): three disjoint witness triples T_ij = {(i,i),(i,j),(j,i)} for (i,j) = (0,1), (1,2), (2,0);
each triple holds at least one error, and disjoint triples give three distinct errors.
WHY-LINKS: on T_ij a perfect match would need u_i v_i = 0 with u_i v_j = 1 and u_j v_i = 1; the zero product
kills u_i or v_i, and either one kills one of the two ones (no field can hold 1 = 0).
TICKS: one triple check per pair (3), one distinctness check per pair of picks (3).
BREAK: the bound is sharp in shape but the triples must be disjoint; overlapping triples such as T_01 and T_10
share (0,1)/(1,0) and would only give two errors. -/

theorem three_le_of_mem {α : Type*} [DecidableEq α] {S : Finset α} {p q r : α}
    (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (h1 : p ≠ q) (h2 : p ≠ r) (h3 : q ≠ r) : 3 ≤ S.card := by
  have hsub : ({p, q, r} : Finset α) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hc : ({p, q, r} : Finset α).card = 3 := Finset.card_eq_three.mpr ⟨p, q, r, h1, h2, h3, rfl⟩
  exact hc ▸ Finset.card_le_card hsub

theorem t_92d1e6a2d48e : ∀ (F : Type) [Field F] [DecidableEq F] (A : Matrix (Fin 3) (Fin 3) F), (∀ i j, A i j = if i = j then 0 else 1) → ∀ u v : Fin 3 → F, 3 ≤ (Finset.univ.filter (fun p : Fin 3 × Fin 3 => A p.1 p.2 ≠ u p.1 * v p.2)).card := by
  intro F _ _ A hA u v
  have key : ∀ i j : Fin 3, i ≠ j →
      (i, i) ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 => A p.1 p.2 ≠ u p.1 * v p.2) ∨
      (i, j) ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 => A p.1 p.2 ≠ u p.1 * v p.2) ∨
      (j, i) ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 => A p.1 p.2 ≠ u p.1 * v p.2) := by
    intro i j hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hcon
    push_neg at hcon
    obtain ⟨hii, hij', hji⟩ := hcon
    rw [hA] at hii hij' hji
    simp only [if_true, if_neg hij, if_neg (Ne.symm hij)] at hii hij' hji
    rcases mul_eq_zero.mp hii.symm with h | h
    · rw [h, zero_mul] at hij'; exact one_ne_zero hij'
    · rw [h, mul_zero] at hji; exact one_ne_zero hji
  rcases key 0 1 (by decide) with h1 | h1 | h1 <;>
  rcases key 1 2 (by decide) with h2 | h2 | h2 <;>
  rcases key 2 0 (by decide) with h3 | h3 | h3 <;>
  exact three_le_of_mem h1 h2 h3 (by decide) (by decide) (by decide)

#print axioms t_92d1e6a2d48e

/- Pre-solve for pnp row 56f77e2bfc7c (council run-2314, hunt/2026-12-12-2315). Created with AI assistance.
DMP frame (COUNT): a binary gate g with one input frozen at b leaves a map Bool → Bool; there are exactly
2^2 = 4 such maps (const false, const true, id, not), fixed by the two values g false b and g true b.
WHY-LINKS: two bits in, four cases out, one case per unary map. TICKS: one split per bit (2), one funext per case (4).
BREAK: if the frozen input could vary with x (not a constant b), the restriction is no longer a function of x alone
and the four-way count is not forced; the statement freezes b, so the count holds. -/

/- The hub statement opens `PEqualNP.Library` but uses none of its defs; with only Mathlib imported, the namespace
has to exist for `open ... in` to parse (judge error 23:19 CET: "unknown namespace `PEqualNP.Library`"). An empty
namespace block declares nothing (no def, no axiom). -/
namespace PEqualNP.Library
end PEqualNP.Library

theorem t_56f77e2bfc7c : open PEqualNP.Library in
∀ (g : Bool → Bool → Bool) (b : Bool), (fun x => g x b) = (fun _ => false) ∨ (fun x => g x b) = (fun _ => true) ∨ (fun x => g x b) = (fun x => x) ∨ (fun x => g x b) = (fun x => !x) := by
  intro g b
  cases h1 : g true b <;> cases h0 : g false b <;> simp [funext_iff, Bool.forall_bool, h1, h0]

#print axioms t_56f77e2bfc7c
