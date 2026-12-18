import Mathlib

/-!
DMP / PDL IM Frame (17ace78e9839 — TH2-PROJECTIVE-LINE-MSP-UB):
- COUNT: a field F, n : ℕ, an injective labeling a : Fin n → F of the n parties by field elements;
  n rows, each a vector in F^2; one target t : F^2; one party label per row.
- Brick: ProjectiveLineMSP (rows (1, a r) on the projective line, target (0, 1)).
- Quoted source: hub task 17ace78e9839 statement ("TH2-PROJECTIVE-LINE-MSP-UB (Mathlib): given an
  injective map a : Fin n -> F into any field F, construct an n-row monotone span program ...").
- WHY-LINKS:
  (1) Two distinct rows r, s: (1, a r) - (1, a s) = (0, a r - a s) with a r - a s ≠ 0 (injectivity),
      so (0, 1) lies in the span of any two rows with true labels.
  (2) One row r: a combination c • (1, a r) = (0, 1) forces c = 0 and then 0 = 1.
  (3) No row: the span is {0}, and (0, 1) ≠ 0.
- TICKS: card ≥ 2 -> two witnesses -> (1); card ≤ 1 -> card = 0 (3) or card = 1 (2).
- BREAK: without injectivity, two rows with a r = a s are equal, their difference is 0, and (1) fails;
  the hypothesis a injective is used exactly there.
-/

theorem t_17ace78e9839 :
  ∀ {F : Type} [Field F] (n : ℕ) (a : Fin n → F), Function.Injective a →
    ∃ (M : Matrix (Fin n) (Fin 2) F) (t : Fin 2 → F) (lab : Fin n → Fin n),
      ∀ x : Fin n → Bool,
        (t ∈ Submodule.span F { v : Fin 2 → F | ∃ r : Fin n, x (lab r) = true ∧ M r = v }) ↔
        2 ≤ (Finset.univ.filter fun i : Fin n => x i = true).card := by
  intro F _ n a ha
  refine ⟨fun r => ![1, a r], ![0, 1], id, ?_⟩
  intro x
  set T : Finset (Fin n) := Finset.univ.filter fun i : Fin n => x i = true with hT
  have hmemT : ∀ r, r ∈ T ↔ x r = true := by intro r; simp [hT]
  set G : Set (Fin 2 → F) := { v : Fin 2 → F | ∃ r : Fin n, x (id r) = true ∧ (fun r => ![1, a r] : Fin n → Fin 2 → F) r = v } with hG
  constructor
  · intro hmem
    by_contra hlt
    rw [not_le] at hlt
    by_cases hemp : T.card = 0
    · have hG0 : G = ∅ := by
        ext v
        simp only [hG, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨r, hr, -⟩
        have hrT : r ∈ T := (hmemT r).2 hr
        rw [Finset.card_eq_zero.1 hemp] at hrT
        simp at hrT
      rw [hG0, Submodule.span_empty, Submodule.mem_bot] at hmem
      have := congrFun hmem 1
      simp at this
    · have hcard1 : T.card = 1 := by omega
      obtain ⟨r0, hr0⟩ := Finset.card_eq_one.1 hcard1
      have key : ∀ v ∈ Submodule.span F G, v 1 = v 0 * a r0 := by
        intro v hv
        induction hv using Submodule.span_induction with
        | mem v hv =>
          obtain ⟨r, hr, rfl⟩ := hv
          have hrT : r ∈ T := (hmemT r).2 hr
          rw [hr0] at hrT
          have : r = r0 := by simpa using hrT
          subst this
          simp
        | zero => simp
        | add u v _ _ hu hv => simp [hu, hv, add_mul]
        | smul c u _ hu => simp [hu]; ring
      have hk := key _ hmem
      simp at hk
  · intro h2
    have h2' : 1 < T.card := h2
    obtain ⟨r, hr, s, hs, hrs⟩ := Finset.one_lt_card.1 h2'
    have hGr : (![1, a r] : Fin 2 → F) ∈ G := ⟨r, (hmemT r).1 hr, rfl⟩
    have hGs : (![1, a s] : Fin 2 → F) ∈ G := ⟨s, (hmemT s).1 hs, rfl⟩
    have hdiff : (![1, a r] : Fin 2 → F) - ![1, a s] ∈ Submodule.span F G :=
      Submodule.sub_mem _ (Submodule.subset_span hGr) (Submodule.subset_span hGs)
    have hne : a r - a s ≠ 0 := sub_ne_zero.2 (fun h => hrs (ha h))
    have hsm := Submodule.smul_mem _ (a r - a s)⁻¹ hdiff
    have heq : (a r - a s)⁻¹ • ((![1, a r] : Fin 2 → F) - ![1, a s]) = ![0, 1] := by
      ext i
      fin_cases i <;> simp [hne]
    rw [heq] at hsm
    exact hsm
