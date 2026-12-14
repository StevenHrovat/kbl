import Mathlib

/-! # ZetaSupport: a zeta transform of low support is nonzero on many sets (kbl lean/toolkit)

Created with AI assistance. Council pnp/2026-12-14-0221 (run-0219-1214, Celestia executor, no worker ask).
Need evidence [R]: pnp row f870110986f2 (L2 t1 96p, owner lead-equal, og show 2026-12-14 02:2x CET), statement:
"∀ (n : ℕ) (d : Finset (Fin n) → ℤ), (∀ T : Finset (Fin n), 2 < T.card → d T = 0) → (∃ T, d T ≠ 0) →
2 ^ n ≤ 4 * (Finset.filter (fun S : Finset (Fin n) => Finset.sum (Finset.powerset S) d ≠ (0 : ℤ)) Finset.univ).card";
its ASK names the route: "choose a nonzero term of maximal size and partition the inputs by coordinates outside it".

English: if the coefficients `d T` vanish on every set of more than `k` elements and are not all zero, the zeta
transform `S ↦ ∑_{T ⊆ S} d T` is nonzero on at least `2^n / 2^k` of the `2^n` sets (`zeta_support_ge`); the row is the
case `k = 2` (`row_f870110986f2`).

Bricks: `zeta_fibre_zero` (peeling: if the zeta sum vanishes on the whole fibre `U ∪ A`, `A ⊆ B`, then
`∑_{T ⊆ U} d (B ∪ T) = 0`; induction on `B`, `d` generalised, one `Finset.sum_powerset_insert` per point);
`top_coeff` (a nonzero term `T0` of largest size: `∑_{T ⊆ U} d (T0 ∪ T) = d T0` for `U` disjoint from `T0`).
BREAK: with `T0` not of largest size a larger superset term can cancel `d T0`; the constant `2^k` is the fibre size.
-/

namespace KBL.ZetaSupport

open Finset


open Finset

/-- Peeling lemma: if the zeta sum of `d` vanishes on every set `U ∪ A` with `A ⊆ B` (`U` disjoint from `B`),
then the `B`-shifted zeta sum `∑_{T ⊆ U} d (B ∪ T)` vanishes. -/
theorem zeta_fibre_zero {α : Type} [DecidableEq α] (B : Finset α) :
    ∀ (d : Finset α → ℤ) (U : Finset α), Disjoint U B →
      (∀ A ⊆ B, ∑ T ∈ (U ∪ A).powerset, d T = 0) → ∑ T ∈ U.powerset, d (B ∪ T) = 0 := by
  induction B using Finset.induction_on with
  | empty =>
    intro d U _ h
    have h0 := h ∅ (Finset.empty_subset _)
    simpa using h0
  | @insert b B hb ih =>
    intro d U hdis h
    have hbU : b ∉ U := fun hbU => (Finset.disjoint_left.mp hdis) hbU (Finset.mem_insert_self b B)
    have hdisB : Disjoint U B := Finset.disjoint_of_subset_right (Finset.subset_insert b B) hdis
    have key := ih (fun T => d (insert b T)) U hdisB (by
      intro A hA
      have hbUA : b ∉ U ∪ A := by
        rw [Finset.mem_union]; rintro (h1 | h1)
        · exact hbU h1
        · exact hb (hA h1)
      have h1 := h A (hA.trans (Finset.subset_insert b B))
      have h2 := h (insert b A) (Finset.insert_subset_insert b hA)
      rw [Finset.union_insert, Finset.sum_powerset_insert hbUA] at h2
      show ∑ T ∈ (U ∪ A).powerset, d (insert b T) = 0
      linarith)
    simpa [Finset.insert_union] using key

/-- The top coefficient: with `T0` a nonzero term of largest size and `U` disjoint from it,
`∑_{T ⊆ U} d (T0 ∪ T) = d T0`. -/
theorem top_coeff {α : Type} [DecidableEq α] (d : Finset α → ℤ) (T0 U : Finset α)
    (hmax : ∀ T, d T ≠ 0 → T.card ≤ T0.card) (hdis : Disjoint U T0) :
    ∑ T ∈ U.powerset, d (T0 ∪ T) = d T0 := by
  rw [Finset.sum_eq_single (∅ : Finset α)]
  · simp
  · intro T hT hne
    by_contra hd
    have hle := hmax _ hd
    have hTU : T ⊆ U := Finset.mem_powerset.mp hT
    have hdisT : Disjoint T0 T := Finset.disjoint_of_subset_right hTU hdis.symm
    rw [Finset.card_union_of_disjoint hdisT] at hle
    have : 0 < T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    omega
  · intro h; exact absurd (Finset.empty_mem_powerset U) h


/-- General form: support of size at most `k` and not all zero gives `2^n ≤ 2^k * #{S | zeta d S ≠ 0}`. -/
theorem zeta_support_ge (n k : ℕ) (d : Finset (Fin n) → ℤ) (hsupp : ∀ T : Finset (Fin n), k < T.card → d T = 0)
    (hne : ∃ T, d T ≠ 0) :
    2 ^ n ≤ 2 ^ k * (Finset.filter (fun S : Finset (Fin n) => Finset.sum (Finset.powerset S) d ≠ (0 : ℤ))
      Finset.univ).card := by
  classical
  obtain ⟨T1, hT1⟩ := hne
  have hfne : (Finset.univ.filter (fun T : Finset (Fin n) => d T ≠ 0)).Nonempty :=
    ⟨T1, by simp [hT1]⟩
  obtain ⟨T0, hT0mem, hT0max⟩ := Finset.exists_max_image _ Finset.card hfne
  have hT0 : d T0 ≠ 0 := (Finset.mem_filter.mp hT0mem).2
  have hmax : ∀ T, d T ≠ 0 → T.card ≤ T0.card := fun T hT =>
    hT0max T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)
  have hcard : T0.card ≤ k := by
    by_contra h; exact hT0 (hsupp T0 (by omega))
  -- for each U outside T0, a witness A ⊆ T0 with f (U ∪ A) ≠ 0
  have hwit : ∀ U ∈ (T0ᶜ).powerset, ∃ A ⊆ T0, Finset.sum (Finset.powerset (U ∪ A)) d ≠ 0 := by
    intro U hU
    have hdis : Disjoint U T0 := by
      rw [Finset.mem_powerset] at hU
      exact Finset.disjoint_of_subset_left hU disjoint_compl_left
    by_contra hall
    push_neg at hall
    have h0 := zeta_fibre_zero T0 d U hdis hall
    rw [top_coeff d T0 U hmax hdis] at h0
    exact hT0 h0
  choose! g hgsub hgne using hwit
  have hinj : Set.InjOn (fun U => U ∪ g U) ((T0ᶜ).powerset : Set (Finset (Fin n))) := by
    intro U hU V hV hUV
    have hU' : U ⊆ T0ᶜ := Finset.mem_powerset.mp hU
    have hV' : V ⊆ T0ᶜ := Finset.mem_powerset.mp hV
    have key : ∀ W : Finset (Fin n), W ⊆ T0ᶜ → W ∪ g W ⊆ T0 ∪ W → (W ∪ g W) \ T0 = W := by
      intro W hW _
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxT⟩
        · exact hx
        · by_cases hWm : W ∈ (T0ᶜ).powerset
          · exact absurd (hgsub W hWm hx) hxT
          · exact absurd (Finset.mem_powerset.mpr hW) hWm
      · intro hx
        exact ⟨Or.inl hx, by have := hW hx; simpa using this⟩
    have hUe := key U hU' (by intro x; simp only [Finset.mem_union]; tauto)
    have hVe := key V hV' (by intro x; simp only [Finset.mem_union]; tauto)
    simp only at hUV
    rw [← hUe, ← hVe, hUV]
  have hmaps : ∀ U ∈ (T0ᶜ).powerset, (fun U => U ∪ g U) U ∈
      Finset.filter (fun S : Finset (Fin n) => Finset.sum (Finset.powerset S) d ≠ (0 : ℤ)) Finset.univ := by
    intro U hU
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgne U hU⟩
  have hle := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_powerset, Finset.card_compl, Fintype.card_fin] at hle
  have hT0n : T0.card ≤ n := by simpa using Finset.card_le_univ T0
  have hpow : 2 ^ n = 2 ^ T0.card * 2 ^ (n - T0.card) := by
    rw [← pow_add]; congr 1; omega
  have h4 : 2 ^ T0.card ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hcard
  calc 2 ^ n = 2 ^ T0.card * 2 ^ (n - T0.card) := hpow
    _ ≤ 2 ^ k * 2 ^ (n - T0.card) := Nat.mul_le_mul_right _ h4
    _ ≤ 2 ^ k * _ := Nat.mul_le_mul_left _ hle

/-- pnp row f870110986f2, statement byte for byte. -/
theorem row_f870110986f2 : ∀ (n : ℕ) (d : Finset (Fin n) → ℤ), (∀ T : Finset (Fin n), 2 < T.card → d T = 0) → (∃ T, d T ≠ 0) → 2 ^ n ≤ 4 * (Finset.filter (fun S : Finset (Fin n) => Finset.sum (Finset.powerset S) d ≠ (0 : ℤ)) Finset.univ).card := by
  intro n d hsupp hne
  simpa using zeta_support_ge n 2 d hsupp hne

end KBL.ZetaSupport
