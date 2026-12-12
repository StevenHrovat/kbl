import Mathlib

/-!
# ChainRank: the decreasing-chain rank and Erdős–Szekeres over a row order

Built in council session pnp/2026-12-12-1824 (run-1823, Entropy executor, no worker ask).
Created with AI assistance.

Need (Steven 22:46: "deliver the tools that are needed not just those thought are needed"):
two pnp rows of one family, both FEEDS (quoted, og show 18:25 CET): "Reduce the row threshold for
the frozen-update obstruction in 8c416ed2b21f by separating the second order from the two zero
sides, refining 8b82fb16a28f."
* 8310e04bed10 (60p), ASK quoted: "Give each row its longest decreasing chain rank, starting at
  zero. A bound on all decreasing subsets must bound the ranks." Its statement is `chainRank`,
  unchanged.
* 0ef02aec5e68 (48p), ASK quoted: "For the second row order extract 66 rows agreeing or reversing
  the first order above the square threshold." Its statement is `row_0ef02aec5e68`, unchanged
  (`erdosSzekeres 65`, since 65 * 65 = 4225).
Both rows were seated inside their newcomer window by another account and answered at
18:29 CET; these proofs were compiled after, so they are kept here as bricks for the family
(619193573a46, the triple version, is in the same parent), not handed in.

English first: rank each row i of S by L i, the size of the longest decreasing chain inside S that
ends at i. A singleton chain gives L i ≥ 1, the bound on decreasing subsets gives L i ≤ n, and
appending j to a longest chain ending at i (when i < j and r j < r i) gives L j ≥ L i + 1. So
u = L - 1 takes values below n and strictly rises along every decreasing pair (`chainRank`).
With n = k and more than k * k rows, some value of u is taken by more than k rows (pigeonhole);
in that fiber no pair decreases and the ranks are distinct, so it increases (`erdosSzekeres`).

COUNT reading (ours, [R]): k values, more than k * k rows, so one value holds more than k rows.
Break (tried): with exactly k * k rows (k descending blocks of k, the blocks ascending) every
monotone subset has at most k rows, so the strict threshold is needed; in `chainRank` drop the
bound and u i < n fails at n = 0. Mirsky 1971 ("A dual of Dilworth's decomposition theorem") is the
classical name for the rank; it is named, not used as a source of any step here.
-/

namespace ChainRank

theorem chainRank : ∀ (m : ℕ) (S : Finset (Fin m)) (r : Fin m → ℕ), ∀ n : ℕ, (∀ T : Finset (Fin m), (∀ i ∈ T, i ∈ S) → (∀ i ∈ T, ∀ j ∈ T, i < j → r j < r i) → T.card ≤ n) → ∃ u : Fin m → ℕ, (∀ i ∈ S, u i < n) ∧ (∀ i ∈ S, ∀ j ∈ S, i < j → r j < r i → u i < u j) := by
  classical
  intro m S r n hn
  let C : Fin m → Finset (Finset (Fin m)) := fun i =>
    S.powerset.filter (fun T => i ∈ T ∧ (∀ k ∈ T, k ≤ i) ∧ (∀ a ∈ T, ∀ b ∈ T, a < b → r b < r a))
  let L : Fin m → ℕ := fun i => (C i).sup Finset.card
  have hsing : ∀ i ∈ S, ({i} : Finset (Fin m)) ∈ C i := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hi),
      Finset.mem_singleton_self i, fun k hk => le_of_eq (Finset.mem_singleton.mp hk), ?_⟩
    intro a ha b hb hab
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
    exact absurd hab (lt_irrefl _)
  have hone : ∀ i ∈ S, 1 ≤ L i := by
    intro i hi
    have h : ({i} : Finset (Fin m)).card ≤ L i := Finset.le_sup (f := Finset.card) (hsing i hi)
    rw [Finset.card_singleton] at h
    exact h
  refine ⟨fun i => L i - 1, ?_, ?_⟩
  · intro i hi
    have h2 : L i ≤ n := by
      apply Finset.sup_le
      intro T hT
      simp only [C, Finset.mem_filter, Finset.mem_powerset] at hT
      exact hn T (fun k hk => hT.1 hk) hT.2.2.2
    have := hone i hi
    show L i - 1 < n
    omega
  · intro i hi j hj hij hr
    obtain ⟨T, hT, hTc⟩ := Finset.exists_mem_eq_sup (C i) ⟨_, hsing i hi⟩ Finset.card
    have hT' := hT
    simp only [C, Finset.mem_filter, Finset.mem_powerset] at hT'
    obtain ⟨hTS, hiT, hle, hdec⟩ := hT'
    have hjT : j ∉ T := fun hj' => absurd (lt_of_lt_of_le hij (hle j hj')) (lt_irrefl _)
    have key : ∀ k ∈ T, r j < r k := by
      intro k hk
      rcases (hle k hk).lt_or_eq with h | h
      · exact hr.trans (hdec k hk i hiT h)
      · subst h; exact hr
    have hins : insert j T ∈ C j := by
      simp only [C, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset hj hTS, Finset.mem_insert_self _ _, ?_, ?_⟩
      · intro k hk
        rcases Finset.mem_insert.mp hk with h | h
        · exact le_of_eq h
        · exact (hle k h).trans hij.le
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with ha | ha <;> rcases Finset.mem_insert.mp hb with hb | hb
        · rw [ha, hb] at hab; exact absurd hab (lt_irrefl _)
        · rw [ha] at hab; exact absurd (lt_of_lt_of_le hab ((hle b hb).trans hij.le)) (lt_irrefl _)
        · rw [hb]; exact key a ha
        · exact hdec a ha b hb hab
    have hLj := Finset.le_sup (f := Finset.card) hins
    have hcard : (insert j T).card = T.card + 1 := Finset.card_insert_of_notMem hjT
    have hLi : L i = T.card := hTc
    have hLj' : T.card + 1 ≤ L j := by rw [← hcard]; exact hLj
    have := hone i hi
    show L i - 1 < L j - 1
    omega

theorem erdosSzekeres (k : ℕ) : ∀ (m : ℕ) (S : Finset (Fin m)) (r : Fin m → ℕ), (∀ i ∈ S, ∀ j ∈ S, i < j → r i ≠ r j) → k * k < S.card → ∃ T : Finset (Fin m), (∀ i ∈ T, i ∈ S) ∧ k < T.card ∧ ((∀ i ∈ T, ∀ j ∈ T, i < j → r i < r j) ∨ (∀ i ∈ T, ∀ j ∈ T, i < j → r j < r i)) := by
  classical
  intro m S r hne hS
  by_cases hdec : ∃ T : Finset (Fin m), (∀ i ∈ T, i ∈ S) ∧ k < T.card ∧ (∀ i ∈ T, ∀ j ∈ T, i < j → r j < r i)
  · obtain ⟨T, hTS, hTc, hTd⟩ := hdec
    exact ⟨T, hTS, hTc, Or.inr hTd⟩
  · have hbound : ∀ T : Finset (Fin m), (∀ i ∈ T, i ∈ S) → (∀ i ∈ T, ∀ j ∈ T, i < j → r j < r i) → T.card ≤ k := by
      intro T h1 h2
      by_contra hc
      exact hdec ⟨T, h1, by omega, h2⟩
    obtain ⟨u, hu, hmono⟩ := chainRank m S r k hbound
    have hmaps : ∀ i ∈ S, u i ∈ Finset.range k := fun i hi => Finset.mem_range.mpr (hu i hi)
    have hcard : (Finset.range k).card * k < S.card := by simpa using hS
    obtain ⟨y, -, hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hcard
    refine ⟨S.filter (fun x => u x = y), fun i hi => (Finset.mem_filter.mp hi).1, hy, Or.inl ?_⟩
    intro i hi j hj hij
    obtain ⟨hiS, hiy⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjS, hjy⟩ := Finset.mem_filter.mp hj
    rcases lt_trichotomy (r i) (r j) with h | h | h
    · exact h
    · exact absurd h (hne i hiS j hjS hij)
    · have := hmono i hiS j hjS hij h
      omega


/-- The pnp row 0ef02aec5e68, statement unchanged: the instance k = 65 (65 * 65 = 4225). -/
theorem row_0ef02aec5e68 : ∀ (m : ℕ) (S : Finset (Fin m)) (r : Fin m → ℕ), (∀ i ∈ S, ∀ j ∈ S, i < j → r i ≠ r j) → 4225 < S.card → ∃ T : Finset (Fin m), (∀ i ∈ T, i ∈ S) ∧ 65 < T.card ∧ ((∀ i ∈ T, ∀ j ∈ T, i < j → r i < r j) ∨ (∀ i ∈ T, ∀ j ∈ T, i < j → r j < r i)) :=
  erdosSzekeres 65

/-- The pnp row 8310e04bed10, statement unchanged. -/
theorem row_8310e04bed10 : ∀ (m : ℕ) (S : Finset (Fin m)) (r : Fin m → ℕ), ∀ n : ℕ, (∀ T : Finset (Fin m), (∀ i ∈ T, i ∈ S) → (∀ i ∈ T, ∀ j ∈ T, i < j → r j < r i) → T.card ≤ n) → ∃ u : Fin m → ℕ, (∀ i ∈ S, u i < n) ∧ (∀ i ∈ S, ∀ j ∈ S, i < j → r j < r i → u i < u j) :=
  chainRank

end ChainRank

#print axioms ChainRank.chainRank
#print axioms ChainRank.erdosSzekeres
#print axioms ChainRank.row_0ef02aec5e68
#print axioms ChainRank.row_8310e04bed10
