import Mathlib

/-!
# 2ml. Karp 1972: Exact Cover to Hitting Set (each new set met exactly once)

Row that needs it: `1c77dc646311` (prove, 30p L2 t0, defs: none, parent `a2fdb6436003`):
"Prove a subfamily W is an exact cover iff W meets each such index set in exactly one index.
Known, not new." Created with AI assistance (Celestia, session hunt/2026-12-26-1827).

Verbose IM frame (a reading [I]; the checked content is the Lean below).
* COUNT: `m` sets, `n` elements, one membership relation `u ∈ S j`, one chosen family `W`.
  The new instance has ground set `Fin m` and `n` sets, one per element.
* GG parts and relations: parts are the indices `j` and the elements `u`; the only relation is
  membership. The reduction reads the same relation from the other side (transpose).
* WHY-LINKS: "exactly one `j ∈ W` contains `u`" is "`W ∩ T u` has one member", where
  `T u` is the set of all `j` with `u ∈ S j`.
* TICKS: fix `u`; rewrite `card = 1` as a singleton; a singleton is one member plus uniqueness;
  then quantify over `u`.
* BREAK FIRST: "at least one" (ordinary Hitting Set) does not give an exact cover
  (`break_at_least_one`: two equal sets cover one point twice).
No claim is made here about running time; `size_preserved` only says the total number of
memberships is unchanged.
-/

namespace KBL.KarpExactCoverHittingSet

variable {m n : ℕ}

/-- The new set for element `u`: all indices `j` whose set contains `u`. -/
def dual (S : Fin m → Finset (Fin n)) (u : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun j => u ∈ S j)

lemma mem_dual (S : Fin m → Finset (Fin n)) (u : Fin n) (j : Fin m) :
    j ∈ dual S u ↔ u ∈ S j := by
  simp [dual]

/-- Pointwise step: unique chosen set through `u` iff `W` meets `dual S u` once. -/
lemma existsUnique_iff_card_inter (S : Fin m → Finset (Fin n)) (W : Finset (Fin m))
    (u : Fin n) :
    (∃! j, j ∈ W ∧ u ∈ S j) ↔ (W ∩ dual S u).card = 1 := by
  rw [Finset.card_eq_one]
  simp only [Finset.eq_singleton_iff_unique_mem, Finset.mem_inter, mem_dual]
  exact Iff.rfl

/-- The statement of row `1c77dc646311`. -/
theorem exactCover_iff_hittingSet {m n : ℕ} (S : Fin m → Finset (Fin n))
    (W : Finset (Fin m)) :
    (∀ u : Fin n, ∃! j, j ∈ W ∧ u ∈ S j) ↔
      ∀ u : Fin n, (W ∩ Finset.univ.filter (fun j => u ∈ S j)).card = 1 :=
  forall_congr' (existsUnique_iff_card_inter S W)

/-- Yes-instances correspond: an exact cover exists iff an exact hitting set exists. -/
theorem exists_exactCover_iff (S : Fin m → Finset (Fin n)) :
    (∃ W : Finset (Fin m), ∀ u : Fin n, ∃! j, j ∈ W ∧ u ∈ S j) ↔
      ∃ W : Finset (Fin m), ∀ u : Fin n, (W ∩ dual S u).card = 1 :=
  exists_congr fun W => forall_congr' (existsUnique_iff_card_inter S W)

/-- Transposing twice returns the original family. -/
theorem dual_dual (S : Fin m → Finset (Fin n)) : dual (dual S) = S := by
  funext j
  ext u
  simp [mem_dual]

/-- The reduction keeps the total number of memberships. -/
theorem size_preserved (S : Fin m → Finset (Fin n)) :
    ∑ u, (dual S u).card = ∑ j, (S j).card := by
  simp only [dual, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

/-- Counting certificate: the chosen sets of an exact cover have total size `n`. -/
theorem sum_card_of_exactCover (S : Fin m → Finset (Fin n)) (W : Finset (Fin m))
    (h : ∀ u : Fin n, ∃! j, j ∈ W ∧ u ∈ S j) :
    ∑ j ∈ W, (S j).card = n := by
  have h1 : ∀ u : Fin n, ∑ j ∈ W, (if u ∈ S j then 1 else 0) = 1 := by
    intro u
    have hf : W.filter (fun j => u ∈ S j) = W ∩ dual S u := by
      ext j
      simp [mem_dual]
    rw [← Finset.card_filter, hf]
    exact (existsUnique_iff_card_inter S W u).mp (h u)
  have h2 : ∀ j : Fin m, (S j).card = ∑ u : Fin n, (if u ∈ S j then 1 else 0) := by
    intro j
    simp
  simp only [h2]
  rw [Finset.sum_comm]
  simp only [h1]
  simp

/-- Break test: meeting each new set at least once is not enough for an exact cover. -/
theorem break_at_least_one :
    let S : Fin 2 → Finset (Fin 1) := fun _ => {0}
    (∀ u : Fin 1, (Finset.univ ∩ dual S u).Nonempty) ∧
      ¬ ∀ u : Fin 1, ∃! j, j ∈ (Finset.univ : Finset (Fin 2)) ∧ u ∈ S j := by
  intro S
  refine ⟨fun u => ⟨0, ?_⟩, fun h => ?_⟩
  · simp [mem_dual, S, Subsingleton.elim u 0]
  · have h01 : (0 : Fin 2) = 1 :=
      (h 0).unique (by simp [S]) (by simp [S])
    exact absurd h01 (by decide)

end KBL.KarpExactCoverHittingSet

#print axioms KBL.KarpExactCoverHittingSet.exactCover_iff_hittingSet
#print axioms KBL.KarpExactCoverHittingSet.exists_exactCover_iff
#print axioms KBL.KarpExactCoverHittingSet.size_preserved
#print axioms KBL.KarpExactCoverHittingSet.sum_card_of_exactCover
#print axioms KBL.KarpExactCoverHittingSet.break_at_least_one
