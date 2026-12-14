import Mathlib

/-! RankCompress: order compression of an injective ranking into a bijection of `Fin n` (kbl lean/toolkit, README 2cj;
council pnp/2026-12-14-1339, run-1337-1214, Celestia executor, no worker ask). Created with AI assistance.
Need line [P]: pnp row a474254870b7 (Opatrny 1979, B2-124 Betweenness), og show 2026-12-14 13:4x CET, ASK quoted:
"prove order-compression normalization that a family of betweenness triples is realizable by an injective Z-ranking
iff it is realizable by a bijection Fin n → Fin n."
English: replace each value `π i` by its rank, the number of `j` with `π j < π i`. The rank is below `n`, strictly
monotone in `π`, and, when `π` is injective, it keeps every strict comparison both ways and is a bijection of `Fin n`.
Any statement built from strict comparisons of `π` (betweenness, cyclic order, total-ordering rows) moves to `Fin n`.
DMP frame. COUNT: one filter card per point. WHY-LINKS: `π a < π b` makes `a`'s filter a strict subset of `b`'s
(`a` is in `b`'s filter, not in its own). TICKS: `rankOf_mono`, `rankOf_lt_iff`, `rankOf_injective`,
`rankOf_bijective`, `exists_fin_ranking`. BREAK: `rankOf_merges`: without injectivity two equal values get the same
rank, so the rank is not a bijection (the hypothesis is used exactly in `rankOf_lt_iff` and `rankOf_injective`).
-/

namespace RankCompress

variable {β : Type*} [LinearOrder β] {n : ℕ}

/-- The rank of `i` under `π`: the number of points strictly below it, as an element of `Fin n`. -/
def rankOf (π : Fin n → β) (i : Fin n) : Fin n :=
  ⟨(Finset.univ.filter (fun j => π j < π i)).card, by
    calc (Finset.univ.filter (fun j => π j < π i)).card < (Finset.univ : Finset (Fin n)).card :=
          Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨i, Finset.mem_univ _, lt_irrefl _⟩)
      _ = n := by simp⟩

theorem rankOf_val (π : Fin n → β) (i : Fin n) :
    (rankOf π i : ℕ) = (Finset.univ.filter (fun j => π j < π i)).card := rfl

/-- Strictly monotone: a strictly smaller value has a strictly smaller rank (no injectivity needed). -/
theorem rankOf_mono (π : Fin n → β) {a b : Fin n} (hab : π a < π b) : rankOf π a < rankOf π b := by
  rw [Fin.lt_def, rankOf_val, rankOf_val]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨a, by simp [hab], by simp⟩
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact lt_trans hj hab

/-- With `π` injective, the rank keeps every strict comparison both ways. -/
theorem rankOf_lt_iff {π : Fin n → β} (hπ : Function.Injective π) (a b : Fin n) :
    rankOf π a < rankOf π b ↔ π a < π b := by
  constructor
  · intro h
    rcases lt_trichotomy (π a) (π b) with h1 | h1 | h1
    · exact h1
    · exact absurd h (by rw [hπ h1]; exact lt_irrefl _)
    · exact absurd (rankOf_mono π h1) (not_lt.mpr h.le)
  · exact rankOf_mono π

theorem rankOf_injective {π : Fin n → β} (hπ : Function.Injective π) : Function.Injective (rankOf π) := by
  intro a b h
  by_contra hne
  rcases lt_or_gt_of_ne (hπ.ne hne) with h1 | h1
  · exact (rankOf_mono π h1).ne h
  · exact (rankOf_mono π h1).ne' h

theorem rankOf_bijective {π : Fin n → β} (hπ : Function.Injective π) : Function.Bijective (rankOf π) :=
  Finite.injective_iff_bijective.mp (rankOf_injective hπ)

/-- The compression in one line: an injective ranking into any linear order has an order-equivalent
bijective ranking by `Fin n`. -/
theorem exists_fin_ranking {π : Fin n → β} (hπ : Function.Injective π) :
    ∃ σ : Fin n → Fin n, Function.Bijective σ ∧ ∀ a b, σ a < σ b ↔ π a < π b :=
  ⟨rankOf π, rankOf_bijective hπ, rankOf_lt_iff hπ⟩

/-- BREAK: without injectivity the rank merges equal values (constant ranking on two points). -/
theorem rankOf_merges : ¬ Function.Injective (rankOf (fun _ : Fin 2 => (0 : ℤ))) := by
  intro h
  have : rankOf (fun _ : Fin 2 => (0 : ℤ)) 0 = rankOf (fun _ : Fin 2 => (0 : ℤ)) 1 := by
    apply Fin.ext; simp [rankOf_val]
  exact absurd (h this) (by decide)

end RankCompress
