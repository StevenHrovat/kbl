import Mathlib

theorem circle_card_of_neg_one_nonsquare : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], ringChar F ≠ 2 → ¬ IsSquare (-1 : F) → ∀ c : F, c ≠ 0 → (Finset.univ.filter (fun p : F × F ↦ p.1 ^ 2 + p.2 ^ 2 = c)).card = Fintype.card F + 1 := by
  intro F _ _ _ hchar hnsq c hc
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have hdvd : ringChar F ∣ 2 := by
      have := (CharP.cast_eq_zero_iff F (ringChar F) 2).mp (by simpa using h)
      exact this
    rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | hz
    · have hle : ringChar F ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      have hge : 2 ≤ ringChar F := hp.two_le
      exact hchar (le_antisymm hle hge)
    · rw [hz] at hdvd
      exact absurd (zero_dvd_iff.mp hdvd) (by decide)
  have h1sq : ∀ t : F, 1 + t ^ 2 ≠ 0 := by
    intro t ht
    apply hnsq
    refine ⟨t, ?_⟩
    linear_combination -ht
  have hex : ∃ x₀ y₀ : F, x₀ ^ 2 + y₀ ^ 2 = c := by
    let S : Finset F := Finset.univ.image (fun x : F ↦ x ^ 2)
    have h0S : (0 : F) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by ring⟩
    have hcardS : Fintype.card F + 1 ≤ 2 * S.card := by
      have hfib : (Finset.univ : Finset F).card =
          ∑ y ∈ S, (Finset.univ.filter (fun x : F ↦ x ^ 2 = y)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun x : F ↦ x ^ 2) (t := S)]
        intro x _
        exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
      rw [Finset.card_univ] at hfib
      rw [← Finset.add_sum_erase _ _ h0S] at hfib
      have hfib0 : (Finset.univ.filter (fun x : F ↦ x ^ 2 = 0)).card ≤ 1 := by
        have hsub : Finset.univ.filter (fun x : F ↦ x ^ 2 = 0) ⊆ {0} := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hx ⊢
          exact sq_eq_zero_iff.mp hx
        exact (Finset.card_le_card hsub).trans (by simp)
      have hfibr : ∀ y ∈ S.erase 0, (Finset.univ.filter (fun x : F ↦ x ^ 2 = y)).card ≤ 2 := by
        intro y hy
        have hyS : y ∈ S := Finset.mem_of_mem_erase hy
        rcases Finset.mem_image.mp hyS with ⟨a, _, rfl⟩
        have hsub : Finset.univ.filter (fun x : F ↦ x ^ 2 = a ^ 2) ⊆ {a, -a} := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton] at hx ⊢
          have hmul : (x - a) * (x + a) = 0 := by linear_combination hx
          rcases mul_eq_zero.mp hmul with h1 | h1
          · left; linear_combination h1
          · right; linear_combination h1
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      have hsum : ∑ y ∈ S.erase 0, (Finset.univ.filter (fun x : F ↦ x ^ 2 = y)).card ≤
          2 * (S.erase 0).card := by
        calc ∑ y ∈ S.erase 0, (Finset.univ.filter (fun x : F ↦ x ^ 2 = y)).card
            ≤ ∑ _y ∈ S.erase 0, 2 := Finset.sum_le_sum hfibr
          _ = (S.erase 0).card * 2 := by simp
          _ = 2 * (S.erase 0).card := Nat.mul_comm _ _
      have herase : (S.erase 0).card = S.card - 1 := Finset.card_erase_of_mem h0S
      have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨0, h0S⟩
      omega
    let T : Finset F := S.image (fun s ↦ c - s)
    have hcardT : T.card = S.card := by
      apply Finset.card_image_of_injective
      intro a b hab
      linear_combination -hab
    have hndisj : ¬ Disjoint S T := by
      intro hdisj
      have hu : (S ∪ T).card = S.card + T.card := Finset.card_union_of_disjoint hdisj
      have hle : (S ∪ T).card ≤ Fintype.card F := Finset.card_le_univ (S ∪ T)
      omega
    rcases Finset.not_disjoint_iff.mp hndisj with ⟨s, hsS, hsT⟩
    rcases Finset.mem_image.mp hsS with ⟨x₀, _, hx₀⟩
    rcases Finset.mem_image.mp hsT with ⟨t, htS, hst⟩
    rcases Finset.mem_image.mp htS with ⟨y₀, _, hy₀⟩
    refine ⟨x₀, y₀, ?_⟩
    rw [hx₀, hy₀]
    linear_combination -hst
  rcases hex with ⟨x₀, y₀, hxy⟩
  let C : Finset (F × F) := Finset.univ.filter (fun p : F × F ↦ p.1 ^ 2 + p.2 ^ 2 = c)
  let Q : F × F := (x₀, -y₀)
  have hQ : Q ∈ C := by
    simp only [C, Q, Finset.mem_filter, Finset.mem_univ, true_and]
    linear_combination hxy
  let lam : F → F := fun t ↦ -(2 * (x₀ + t * y₀)) / (1 + t ^ 2)
  let f : F → F × F := fun t ↦ (x₀ + lam t, y₀ + lam t * t)
  have hlam_zero : ∀ t : F, lam t = 0 ↔ x₀ + t * y₀ = 0 := by
    intro t
    simp only [lam, div_eq_zero_iff, neg_eq_zero, mul_eq_zero, h1sq t, or_false, h2, false_or]
  have hinj : Function.Injective f := by
    intro t₁ t₂ hf
    have h1 : x₀ + lam t₁ = x₀ + lam t₂ := congrArg Prod.fst hf
    have h2' : y₀ + lam t₁ * t₁ = y₀ + lam t₂ * t₂ := congrArg Prod.snd hf
    have hlam_eq : lam t₁ = lam t₂ := add_left_cancel h1
    have hmul : lam t₁ * t₁ = lam t₁ * t₂ := by
      have : lam t₁ * t₁ = lam t₂ * t₂ := add_left_cancel h2'
      rwa [← hlam_eq] at this
    by_cases hl : lam t₁ = 0
    · have ht1 : x₀ + t₁ * y₀ = 0 := (hlam_zero t₁).mp hl
      have ht2 : x₀ + t₂ * y₀ = 0 := (hlam_zero t₂).mp (hlam_eq ▸ hl)
      have hy0 : y₀ ≠ 0 := by
        intro hy
        have hx0 : x₀ = 0 := by rw [hy, mul_zero, add_zero] at ht1; exact ht1
        apply hc
        rw [← hxy, hx0, hy]
        ring
      have hsub : (t₁ - t₂) * y₀ = 0 := by linear_combination ht1 - ht2
      rcases mul_eq_zero.mp hsub with h | h
      · linear_combination h
      · exact absurd h hy0
    · exact mul_left_cancel₀ hl hmul
  have heq : C.erase Q = Finset.univ.image f := by
    ext ⟨x, y⟩
    simp only [C, Q, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨hne, hpt⟩
      by_cases hx : x = x₀
      · have hy2 : (y - y₀) * (y + y₀) = 0 := by
          linear_combination hpt - hxy - (x + x₀) * hx
        have hy_ne : y ≠ -y₀ := fun hy ↦ hne (Prod.ext hx hy)
        have hy : y = y₀ := by
          rcases mul_eq_zero.mp hy2 with h | h
          · linear_combination h
          · exfalso; apply hy_ne; linear_combination h
        have hy0 : y₀ ≠ 0 := by
          intro h
          apply hy_ne
          rw [hy, h, neg_zero]
        refine ⟨-x₀ / y₀, ?_⟩
        have hlin : x₀ + (-x₀ / y₀) * y₀ = 0 := by
          field_simp [hy0]
          ring
        have hl0 : lam (-x₀ / y₀) = 0 := (hlam_zero _).mpr hlin
        simp only [f, hl0, add_zero, zero_mul, hx, hy]
      · let d : F := x - x₀
        have hd : d ≠ 0 := sub_ne_zero.mpr hx
        let t : F := (y - y₀) / d
        have htd : d * t = y - y₀ := mul_div_cancel₀ (y - y₀) hd
        have hquad : d * (2 * (x₀ + t * y₀) + d * (1 + t ^ 2)) = 0 := by
          have h1 : x₀ + d = x := by dsimp [d]; ring
          have h2' : y₀ + d * t = y := by rw [htd]; ring
          calc d * (2 * (x₀ + t * y₀) + d * (1 + t ^ 2))
              = (x₀ + d) ^ 2 + (y₀ + d * t) ^ 2 - (x₀ ^ 2 + y₀ ^ 2) := by ring
            _ = x ^ 2 + y ^ 2 - (x₀ ^ 2 + y₀ ^ 2) := by rw [h1, h2']
            _ = c - c := by rw [hpt, hxy]
            _ = 0 := sub_self c
        have hzero : 2 * (x₀ + t * y₀) + d * (1 + t ^ 2) = 0 :=
          (mul_eq_zero.mp hquad).resolve_left hd
        have hlam_d : lam t = d := by
          dsimp [lam]
          rw [div_eq_iff (h1sq t)]
          linear_combination -hzero
        refine ⟨t, ?_⟩
        simp only [f, hlam_d]
        apply Prod.ext
        · dsimp [d]; ring
        · rw [htd]; ring
    · rintro ⟨t, hf⟩
      rcases Prod.mk.inj hf with ⟨hx, hy⟩
      refine ⟨?_, ?_⟩
      · intro hQeq
        rcases Prod.mk.inj hQeq with ⟨hx0, hy0⟩
        have hl0 : lam t = 0 := by linear_combination hx + hx0
        have hy_neg : 2 * y₀ = 0 := by
          have : y₀ + 0 * t = -y₀ := by rw [← hl0, hy, hy0]
          linear_combination this
        have hy0' : y₀ = 0 := (mul_eq_zero.mp hy_neg).resolve_left h2
        have hlin : x₀ + t * y₀ = 0 := (hlam_zero t).mp hl0
        have hx0' : x₀ = 0 := by rw [hy0', mul_zero, add_zero] at hlin; exact hlin
        apply hc
        rw [← hxy, hx0', hy0']
        ring
      · rw [← hx, ← hy]
        dsimp [lam]
        have hden : 1 + t ^ 2 ≠ 0 := h1sq t
        field_simp [hden]
        linear_combination (1 + t ^ 2) ^ 2 * hxy
  have hcard_erase : (C.erase Q).card = Fintype.card F := by
    rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hcard_C : C.card = (C.erase Q).card + 1 := (Finset.card_erase_add_one hQ).symm
  show C.card = Fintype.card F + 1
  omega
