import Mathlib

/-!
# Brick 2me: Karp k-CNF ↔ Clique constructive witnesses (general `n, m, k`)

Need evidence [R]: pnp hub library rows under parent `a2fdb6436003`:
- `1cd6821fc2d1` (prove open L2 t0 30p): k-CNF → Clique forward (Karp 1972)
- `5a4aa63dff0a` (prove open L2 t0 30p): Clique → k-CNF converse (Karp 1972)

Quoted formal shapes (data only; theorem statements unchanged):
  forward: ∀ n m k L σ, (∀ j, ∃ p, σ (L j p).1 = (L j p).2) →
    ∃ C : Finset (Fin m × Fin k), C.card = m ∧
      ∀ a ∈ C, ∀ b ∈ C, a ≠ b → a.1 ≠ b.1 ∧
        ¬ ((L a.1 a.2).1 = (L b.1 b.2).1 ∧ (L a.1 a.2).2 ≠ (L b.1 b.2).2)
  converse: ∀ n m k L C, C.card = m →
    (∀ a ∈ C, ∀ b ∈ C, a ≠ b → a.1 ≠ b.1 ∧
      ¬ ((L a.1 a.2).1 = (L b.1 b.2).1 ∧ (L a.1 a.2).2 ≠ (L b.1 b.2).2)) →
    ∃ σ : Fin n → Bool, ∀ j, ∃ p, σ (L j p).1 = (L j p).2)

DMP / PDL IM frame (verbose IM):
- SAY: a satisfying assignment picks one true literal per clause; those m positions form a
  conflict-graph clique. Conversely, an m-clique (one position per clause, no complementary
  pair) defines a partial assignment that extends to a satisfying σ.
- COUNT: |C| = m; one vertex per clause index in `Fin m`.
- WHY-LINKS:
  1. [phase 0, 1.0] Forward: `Classical.choose` on each clause's existential yields `p : Fin m → Fin k`;
     the image `{(j, p j)}` has card `m` (injective on clause index).
  2. [phase 0, 1.0] Two true literals of opposite polarity on the same variable cannot both hold
     under σ, so the conflict-graph edge condition is forced.
  3. [phase 0, 1.0] Converse: the clique's unique position per clause defines a partial map on
     variables; extend by `false` on unset vars; each clause is witnessed by its clique vertex.
- TICKS: `cnf_to_clique`, `clique_covers_clauses`, `clique_to_cnf`, `break_unsat_blocks_forward`.
- BREAK: if σ fails some clause, the forward choose is unavailable (no forced clique from a
  non-satisfying assignment).
- Source: R. M. Karp (1972), "Reducibility among combinatorial problems", in Complexity of
  Computer Computations (Miller/Thatcher), Plenum, pp. 85–103. Mathlib only; no hub imports.
  Created with AI assistance.
-/

namespace KBL.KarpCnfClique

/-- Literal table: clause `j`, position `p` carries variable index and polarity. -/
abbrev Lit (n m k : ℕ) := Fin m → Fin k → Fin n × Bool

/-- Conflict-graph clique condition on a set of clause-positions. -/
def IsClique {n m k : ℕ} (L : Lit n m k) (C : Finset (Fin m × Fin k)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, a ≠ b → a.1 ≠ b.1 ∧
    ¬ ((L a.1 a.2).1 = (L b.1 b.2).1 ∧ (L a.1 a.2).2 ≠ (L b.1 b.2).2)

/-- Forward direction (Karp): a satisfying assignment yields an m-vertex conflict-graph clique. -/
theorem cnf_to_clique {n m k : ℕ} (L : Lit n m k) (σ : Fin n → Bool)
    (hsat : ∀ j : Fin m, ∃ p : Fin k, σ (L j p).1 = (L j p).2) :
    ∃ C : Finset (Fin m × Fin k), C.card = m ∧ IsClique L C := by
  classical
  let p : Fin m → Fin k := fun j => Classical.choose (hsat j)
  have hp : ∀ j, σ (L j (p j)).1 = (L j (p j)).2 := fun j => Classical.choose_spec (hsat j)
  let C : Finset (Fin m × Fin k) := Finset.univ.image (fun j : Fin m => (j, p j))
  refine ⟨C, ?card, ?clique⟩
  case card =>
    refine (Finset.card_image_of_injective Finset.univ ?_).trans (by simp)
    intro a b h
    exact (Prod.mk.injEq _ _ _ _).mp h |>.1
  case clique =>
    intro a ha b hb hne
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    have hji : j ≠ i := fun h => by cases h; exact hne rfl
    refine ⟨hji, ?_⟩
    intro ⟨hvar, hpol⟩
    have hsj' : σ (L j (p j)).1 = (L j (p j)).2 := hp j
    have hsi' : σ (L i (p i)).1 = (L i (p i)).2 := hp i
    rw [hvar] at hsj'
    exact hpol (hsj'.symm.trans hsi')

/-- Every clause index appears in an m-clique (injective projection + card). -/
theorem clique_covers_clauses {n m k : ℕ} (L : Lit n m k) (C : Finset (Fin m × Fin k))
    (hcard : C.card = m) (hclique : IsClique L C) :
    ∀ j : Fin m, ∃ p : Fin k, (j, p) ∈ C := by
  classical
  intro j
  by_contra hmiss
  have hmiss' : ∀ q : Fin k, (j, q) ∉ C := fun q hq => hmiss ⟨q, hq⟩
  have hinj : ∀ a ∈ C, ∀ b ∈ C, a.1 = b.1 → a = b := by
    intro a ha b hb heq
    by_contra hne
    exact (hclique a ha b hb hne).1 heq
  have himg : ∀ a ∈ C, a.1 ≠ j := by
    intro a ha hj
    have eq : a = (j, a.2) := Prod.ext hj rfl
    exact hmiss' a.2 (eq ▸ ha)
  let img := C.image Prod.fst
  have himg_ne : j ∉ img := by
    intro hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
    exact himg a ha rfl
  have hcard_img : img.card = C.card :=
    Finset.card_image_of_injOn (fun a ha b hb heq => hinj a ha b hb heq)
  have hle : img.card ≤ m - 1 := by
    have hsub : img ⊆ Finset.univ.erase j := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun h => by subst h; exact himg_ne hx, Finset.mem_univ _⟩
    exact (Finset.card_le_card hsub).trans (by
      simp [Finset.card_erase_of_mem (Finset.mem_univ j)])
  rw [hcard_img, hcard] at hle
  cases m with
  | zero => exact Fin.elim0 j
  | succ _ => omega

/-- Polarity agreement: two clique vertices on the same variable share polarity. -/
theorem clique_same_var_same_pol {n m k : ℕ} (L : Lit n m k) (C : Finset (Fin m × Fin k))
    (hclique : IsClique L C) {a b : Fin m × Fin k}
    (ha : a ∈ C) (hb : b ∈ C) (hvar : (L a.1 a.2).1 = (L b.1 b.2).1) :
    (L a.1 a.2).2 = (L b.1 b.2).2 := by
  by_cases hne : a = b
  · cases hne; rfl
  · by_contra hpol
    exact (hclique a ha b hb hne).2 ⟨hvar, hpol⟩

/-- Converse direction (Karp): an m-clique yields a satisfying assignment. -/
theorem clique_to_cnf {n m k : ℕ} (L : Lit n m k) (C : Finset (Fin m × Fin k))
    (hcard : C.card = m) (hclique : IsClique L C) :
    ∃ σ : Fin n → Bool, ∀ j : Fin m, ∃ p : Fin k, σ (L j p).1 = (L j p).2 := by
  classical
  have hexists := clique_covers_clauses (L := L) C hcard hclique
  let p : Fin m → Fin k := fun j => Classical.choose (hexists j)
  have hpC : ∀ j, (j, p j) ∈ C := fun j => Classical.choose_spec (hexists j)
  let σ : Fin n → Bool := fun v =>
    if h : ∃ j : Fin m, (L j (p j)).1 = v then
      (L (Classical.choose h) (p (Classical.choose h))).2
    else
      false
  refine ⟨σ, fun j => ⟨p j, ?_⟩⟩
  have hex : ∃ j' : Fin m, (L j' (p j')).1 = (L j (p j)).1 := ⟨j, rfl⟩
  have hσ : σ (L j (p j)).1 =
      (L (Classical.choose hex) (p (Classical.choose hex))).2 := by
    dsimp [σ]
    simp [hex]
  rw [hσ]
  exact clique_same_var_same_pol (L := L) C hclique
    (hpC (Classical.choose hex)) (hpC j) (Classical.choose_spec hex)

/-- Break: a non-satisfying assignment does not unlock the forward choose.
    Concrete: one clause `x₀ = true`, assignment `σ = false` fails. -/
theorem break_unsat_blocks_forward :
    ¬ (∀ _j : Fin 1, ∃ _p : Fin 1, (false : Bool) = true) := by
  intro h
  obtain ⟨_, hp⟩ := h 0
  exact Bool.false_ne_true hp

end KBL.KarpCnfClique
