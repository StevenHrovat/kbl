import Mathlib

/-!
# NisanCutRank: Exact Nisan (1991) cut ranks `Nat.choose n k` for nc permanent and Cayley determinant
(KBL toolkit, brick 2mt)

Need evidence: pnp hub row `6ac576978882` (prove drafted L2 t0 r1 60p, area `not-gates`,
parent `87d6b7b7b4b1`):
- Ask: "NISAN-N4 (small case): the n=4 cut ranks are 4, 6, 4 for both the nc permanent and the
  nc Cayley determinant. Route: rows with the same image set are equal up to sign; the
  image-set matrix is a permutation matrix (complements)."
- Feeds `87d6b7b7b4b1`: exact Nisan coefficient ranks `binom(n, k)` for nc det/perm, whose
  sum `2^n` is the exact nc ABP size (Nisan 1991).

This file proves the **general** theorem for every `n : ℕ` and `k ≤ n`:
`(permN n k).rank = Nat.choose n k` and `(detN n k).rank = Nat.choose n k`,
and deduces the exact hub statement `hub_6ac576978882` as a direct corollary.

DMP / PDL IM frame (verbose IM):
- SAY: For `k ≤ n`, `Fin.append a b : Fin (k + (n - k)) → Fin n` is injective iff `a` and `b`
  are injective with complementary images `image b = (image a)ᶜ`. Every inversion of
  `Fin.append a b` lies inside `a`, inside `b`, or across `(image a) × (image a)ᶜ`, so the
  sign `(-1)^{inv(append a b)}` factors as `sign(a) · sign_cross(image a) · sign(b)`.
  Thus both `permN n k` and `detN n k` factor through the `Nat.choose n k`-dimensional space
  indexed by `k`-element subsets `S ⊆ Fin n`, and restricting to canonical order embeddings
  of `S` and `Sᶜ` yields the identity matrix `1` of size `Nat.choose n k`.
- COUNT: upper bound `rank ≤ Fintype.card {S : Finset (Fin n) // S.card = k} = Nat.choose n k`
  from the factorization `M = L * R`; lower bound `Nat.choose n k ≤ rank` from `P * M * Q = 1`.
- WHY-LINKS:
  1. `injective_append_iff`: characterizes injective `Fin.append a b` via complementary images.
  2. `invCount_append` + `crossInv_eq_setCross`: decomposes inversions into intra-`a`, intra-`b`,
     and image-set-only cross inversions.
  3. `permN_eq_mul` / `selector_permN` → `permN_rank`.
  4. `detN_eq_mul` / `selector_detN` → `detN_rank`.
  5. `hub_6ac576978882`: exact hub statement at `n = 4`, `k = 1, 2, 3`.
- BREAK: `break_permN_non_injective_row_zero`, `break_detN_sign_flip`.
- Block check: Mathlib only; no hub imports. Created with AI assistance.
-/

namespace KBL.NisanCutRank

open scoped BigOperators

/-- Hub definition of the non-commutative permanent cut matrix. -/
noncomputable def permN (n k : ℕ) : Matrix (Fin k → Fin n) (Fin (n - k) → Fin n) ℚ :=
  Matrix.of fun a b ↦ if Function.Injective (Fin.append a b) then 1 else 0

/-- Hub inversion count of a tuple `f : Fin m → Fin n`. -/
def invCount {m n : ℕ} (f : Fin m → Fin n) : ℕ :=
  (Finset.univ.filter fun p : Fin m × Fin m ↦
    p.1.val + 1 ≤ p.2.val ∧ (f p.2).val + 1 ≤ (f p.1).val).card

/-- Hub definition of the non-commutative Cayley determinant cut matrix. -/
noncomputable def detN (n k : ℕ) : Matrix (Fin k → Fin n) (Fin (n - k) → Fin n) ℚ :=
  Matrix.of fun a b ↦
    if Function.Injective (Fin.append a b) then
      (-1 : ℚ) ^ (Finset.univ.filter fun p : Fin (k + (n - k)) × Fin (k + (n - k)) ↦
        p.1.val + 1 ≤ p.2.val ∧
        (Fin.append a b p.2).val + 1 ≤ (Fin.append a b p.1).val).card
    else 0

/-- `k`-element subsets of `Fin n`. -/
abbrev KSet (n k : ℕ) := {S : Finset (Fin n) // S.card = k}

lemma card_KSet (n k : ℕ) : Fintype.card (KSet n k) = Nat.choose n k := by
  have h : (Finset.univ.powersetCard k : Finset (Finset (Fin n))).card = Nat.choose n k := by
    simp [Finset.card_powersetCard]
  rw [← h]
  refine (Fintype.card_of_bijective
    (f := fun (S : KSet n k) =>
      (⟨S.1, by simp [Finset.mem_powersetCard, S.2]⟩ :
        {s // s ∈ (Finset.univ.powersetCard k : Finset (Finset (Fin n)))})) ?_).trans
    (Fintype.card_coe _)
  constructor
  · intro x y hxy
    cases x; cases y; simpa using hxy
  · intro ⟨s, hs⟩
    rw [Finset.mem_powersetCard] at hs
    exact ⟨⟨s, hs.2⟩, rfl⟩

lemma image_card_of_injective {m n : ℕ} {f : Fin m → Fin n} (hf : Function.Injective f) :
    (Finset.univ.image f).card = m := by
  rw [Finset.card_image_of_injective _ hf, Finset.card_fin]

lemma card_compl_KSet {n k : ℕ} (S : KSet n k) : S.1ᶜ.card = n - k := by
  rw [Finset.card_compl, Fintype.card_fin, S.2]

lemma injective_append_iff {n k : ℕ}
    (a : Fin k → Fin n) (b : Fin (n - k) → Fin n) :
    Function.Injective (Fin.append a b) ↔
      Function.Injective a ∧ Function.Injective b ∧
        Finset.univ.image b = (Finset.univ.image a)ᶜ := by
  constructor
  · intro hab
    have ha : Function.Injective a := by
      intro i j hij
      have h1 : Fin.append a b (Fin.castAdd (n - k) i) = Fin.append a b (Fin.castAdd (n - k) j) := by
        simpa [Fin.append_left] using hij
      exact Fin.castAdd_injective _ _ (hab h1)
    have hb : Function.Injective b := by
      intro i j hij
      have h1 : Fin.append a b (Fin.natAdd k i) = Fin.append a b (Fin.natAdd k j) := by
        simpa [Fin.append_right] using hij
      exact Fin.natAdd_injective _ _ (hab h1)
    refine ⟨ha, hb, ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      rw [Finset.mem_compl]
      intro hxa
      rcases Finset.mem_image.mp hxa with ⟨i, _, hi⟩
      have h1 : Fin.append a b (Fin.castAdd (n - k) i) = Fin.append a b (Fin.natAdd k j) := by
        simpa [Fin.append_left, Fin.append_right] using hi
      have h2 := congrArg Fin.val (hab h1)
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h2
      omega
    · rw [Finset.card_compl, Fintype.card_fin, image_card_of_injective ha, image_card_of_injective hb]
  · rintro ⟨ha, hb, himg⟩
    intro x y
    refine Fin.addCases (fun i => Fin.addCases (fun j hxy => ?_) (fun j hxy => ?_) y)
      (fun i => Fin.addCases (fun j hxy => ?_) (fun j hxy => ?_) y) x
    · simp only [Fin.append_left] at hxy
      exact congrArg (Fin.castAdd (n - k)) (ha hxy)
    · simp only [Fin.append_left, Fin.append_right] at hxy
      have hmem : a i ∈ Finset.univ.image b := by
        rw [hxy]; exact Finset.mem_image_of_mem b (Finset.mem_univ j)
      rw [himg, Finset.mem_compl] at hmem
      exact (hmem (Finset.mem_image_of_mem a (Finset.mem_univ i))).elim
    · simp only [Fin.append_left, Fin.append_right] at hxy
      have hmem : a j ∈ Finset.univ.image b := by
        rw [← hxy]; exact Finset.mem_image_of_mem b (Finset.mem_univ i)
      rw [himg, Finset.mem_compl] at hmem
      exact (hmem (Finset.mem_image_of_mem a (Finset.mem_univ j))).elim
    · simp only [Fin.append_right] at hxy
      exact congrArg (Fin.natAdd k) (hb hxy)

/-- Cross inversions between `a` and `b`. -/
def crossInv {n k : ℕ} (a : Fin k → Fin n) (b : Fin (n - k) → Fin n) : ℕ :=
  (Finset.univ.filter fun p : Fin k × Fin (n - k) ↦
    (b p.2).val + 1 ≤ (a p.1).val).card

/-- Cross inversions determined solely by the image set `S`. -/
def setCross {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦
    p.1 ∈ S ∧ p.2 ∉ S ∧ p.2.val + 1 ≤ p.1.val).card

lemma invCount_append {n k : ℕ} (a : Fin k → Fin n) (b : Fin (n - k) → Fin n) :
    invCount (Fin.append a b) = invCount a + invCount b + crossInv a b := by
  unfold invCount crossInv
  let P := fun p : Fin (k + (n - k)) × Fin (k + (n - k)) =>
    p.1.val + 1 ≤ p.2.val ∧ (Fin.append a b p.2).val + 1 ≤ (Fin.append a b p.1).val
  let S := Finset.univ.filter P
  let S1 := S.filter fun p => p.1.val < k ∧ p.2.val < k
  let S2 := S.filter fun p => k ≤ p.1.val ∧ k ≤ p.2.val
  let S3 := S.filter fun p => p.1.val < k ∧ k ≤ p.2.val
  have hS : S = S1 ∪ S2 ∪ S3 := by
    ext p
    simp only [S, S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P]
    constructor
    · intro hp
      by_cases h1 : p.1.val < k
      · by_cases h2 : p.2.val < k
        · exact Or.inl (Or.inl ⟨hp, h1, h2⟩)
        · exact Or.inr ⟨hp, h1, Nat.le_of_not_lt h2⟩
      · have h2 : k ≤ p.2.val := by omega
        exact Or.inl (Or.inr ⟨hp, Nat.le_of_not_lt h1, h2⟩)
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S1, S2, Finset.mem_filter] at hp1 hp2
    omega
  have hd123 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]
    intro p hp12 hp3
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter] at hp12 hp3
    rcases hp12 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
  have hcard : S.card = S1.card + S2.card + S3.card := by
    rw [hS, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
  have h1 : S1.card = (Finset.univ.filter fun p : Fin k × Fin k ↦
      p.1.val + 1 ≤ p.2.val ∧ (a p.2).val + 1 ≤ (a p.1).val).card := by
    symm
    refine Finset.card_bij (fun p _ => (Fin.castAdd (n - k) p.1, Fin.castAdd (n - k) p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and, P,
        Fin.val_castAdd, Fin.append_left]
      exact ⟨hp, p.1.isLt, p.2.isLt⟩
    · intro p1 _ p2 _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.castAdd_injective _ _ h.1) (Fin.castAdd_injective _ _ h.2)
    · intro q hq
      simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and, P] at hq
      let i1 : Fin k := ⟨q.1.val, hq.2.1⟩
      let i2 : Fin k := ⟨q.2.val, hq.2.2⟩
      have ha1 : Fin.append a b q.1 = a i1 := by
        have hq1 : q.1 = Fin.castAdd (n - k) i1 := Fin.ext rfl
        rw [hq1, Fin.append_left]
      have ha2 : Fin.append a b q.2 = a i2 := by
        have hq2 : q.2 = Fin.castAdd (n - k) i2 := Fin.ext rfl
        rw [hq2, Fin.append_left]
      refine ⟨(i1, i2), ?_, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hq.1.1, by rw [← ha1, ← ha2]; exact hq.1.2⟩
  have h2 : S2.card = (Finset.univ.filter fun p : Fin (n - k) × Fin (n - k) ↦
      p.1.val + 1 ≤ p.2.val ∧ (b p.2).val + 1 ≤ (b p.1).val).card := by
    symm
    refine Finset.card_bij (fun p _ => (Fin.natAdd k p.1, Fin.natAdd k p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [S2, S, Finset.mem_filter, Finset.mem_univ, true_and, P,
        Fin.val_natAdd, Fin.append_right]
      exact ⟨⟨by omega, hp.2⟩, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    · intro p1 _ p2 _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.natAdd_injective _ _ h.1) (Fin.natAdd_injective _ _ h.2)
    · intro q hq
      simp only [S2, S, Finset.mem_filter, Finset.mem_univ, true_and, P] at hq
      let j1 : Fin (n - k) := ⟨q.1.val - k, by omega⟩
      let j2 : Fin (n - k) := ⟨q.2.val - k, by omega⟩
      have hb1 : Fin.append a b q.1 = b j1 := by
        have hq1 : q.1 = Fin.natAdd k j1 := Fin.ext (by dsimp [j1]; omega)
        rw [hq1, Fin.append_right]
      have hb2 : Fin.append a b q.2 = b j2 := by
        have hq2 : q.2 = Fin.natAdd k j2 := Fin.ext (by dsimp [j2]; omega)
        rw [hq2, Fin.append_right]
      refine ⟨(j1, j2), ?_, Prod.ext (Fin.ext (by dsimp [j1]; omega)) (Fin.ext (by dsimp [j2]; omega))⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by dsimp [j1, j2]; omega, by rw [← hb1, ← hb2]; exact hq.1.2⟩
  have h3 : S3.card = (Finset.univ.filter fun p : Fin k × Fin (n - k) ↦
      (b p.2).val + 1 ≤ (a p.1).val).card := by
    symm
    refine Finset.card_bij (fun p _ => (Fin.castAdd (n - k) p.1, Fin.natAdd k p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [S3, S, Finset.mem_filter, Finset.mem_univ, true_and, P,
        Fin.val_castAdd, Fin.val_natAdd, Fin.append_left, Fin.append_right]
      exact ⟨⟨by omega, hp⟩, p.1.isLt, Nat.le_add_right _ _⟩
    · intro p1 _ p2 _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.castAdd_injective _ _ h.1) (Fin.natAdd_injective _ _ h.2)
    · intro q hq
      simp only [S3, S, Finset.mem_filter, Finset.mem_univ, true_and, P] at hq
      let i1 : Fin k := ⟨q.1.val, hq.2.1⟩
      let j2 : Fin (n - k) := ⟨q.2.val - k, by omega⟩
      have ha1 : Fin.append a b q.1 = a i1 := by
        have hq1 : q.1 = Fin.castAdd (n - k) i1 := Fin.ext rfl
        rw [hq1, Fin.append_left]
      have hb2 : Fin.append a b q.2 = b j2 := by
        have hq2 : q.2 = Fin.natAdd k j2 := Fin.ext (by dsimp [j2]; omega)
        rw [hq2, Fin.append_right]
      refine ⟨(i1, j2), ?_, Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp [j2]; omega))⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← ha1, ← hb2]
      exact hq.1.2
  exact hcard.trans (by rw [h1, h2, h3])

lemma crossInv_eq_setCross {n k : ℕ} {a : Fin k → Fin n} {b : Fin (n - k) → Fin n}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (himg : Finset.univ.image b = (Finset.univ.image a)ᶜ) :
    crossInv a b = setCross (Finset.univ.image a) := by
  unfold crossInv setCross
  refine Finset.card_bij (fun p _ => (a p.1, b p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨Finset.mem_image_of_mem a (Finset.mem_univ p.1), ?_, hp⟩
    have hbmem : b p.2 ∈ Finset.univ.image b := Finset.mem_image_of_mem b (Finset.mem_univ p.2)
    rw [himg, Finset.mem_compl] at hbmem
    exact hbmem
  · intro p1 _ p2 _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (ha h.1) (hb h.2)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases Finset.mem_image.mp hq.1 with ⟨i, _, hi⟩
    have hq2 : q.2 ∈ Finset.univ.image b := by
      rw [himg, Finset.mem_compl]; exact hq.2.1
    rcases Finset.mem_image.mp hq2 with ⟨j, _, hj⟩
    refine ⟨(i, j), ?_, Prod.ext hi hj⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hi, hj]
    exact hq.2.2

/-- Canonical injective tuple for a `k`-element subset `S ⊆ Fin n`. -/
def canonA {n k : ℕ} (S : KSet n k) : Fin k → Fin n :=
  S.1.orderEmbOfFin S.2

lemma canonA_injective {n k : ℕ} (S : KSet n k) : Function.Injective (canonA S) :=
  (S.1.orderEmbOfFin S.2).injective

lemma canonA_image {n k : ℕ} (S : KSet n k) : Finset.univ.image (canonA S) = S.1 := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, canonA]
  constructor
  · rintro ⟨i, rfl⟩
    exact Finset.orderEmbOfFin_mem S.1 S.2 i
  · intro hx
    have hmem : x ∈ Set.range (S.1.orderEmbOfFin S.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    exact hmem

/-- Canonical injective tuple for `Sᶜ`. -/
def canonB {n k : ℕ} (S : KSet n k) : Fin (n - k) → Fin n :=
  S.1ᶜ.orderEmbOfFin (card_compl_KSet S)

lemma canonB_injective {n k : ℕ} (S : KSet n k) :
    Function.Injective (canonB S) :=
  (S.1ᶜ.orderEmbOfFin (card_compl_KSet S)).injective

lemma canonB_image {n k : ℕ} (S : KSet n k) :
    Finset.univ.image (canonB S) = S.1ᶜ := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, canonB]
  constructor
  · rintro ⟨i, rfl⟩
    exact Finset.orderEmbOfFin_mem S.1ᶜ (card_compl_KSet S) i
  · intro hx
    have hmem : x ∈ Set.range (S.1ᶜ.orderEmbOfFin (card_compl_KSet S)) := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    exact hmem

/-! ### Permanent cut rank -/

noncomputable def L_perm (n k : ℕ) : Matrix (Fin k → Fin n) (KSet n k) ℚ :=
  Matrix.of fun a S => if Function.Injective a ∧ Finset.univ.image a = S.1 then 1 else 0

noncomputable def R_perm (n k : ℕ) : Matrix (KSet n k) (Fin (n - k) → Fin n) ℚ :=
  Matrix.of fun S b => if Function.Injective b ∧ Finset.univ.image b = S.1ᶜ then 1 else 0

lemma permN_eq_mul (n k : ℕ) : permN n k = L_perm n k * R_perm n k := by
  ext a b
  simp only [permN, L_perm, R_perm, Matrix.mul_apply, Matrix.of_apply]
  by_cases ha : Function.Injective a
  · let S0 : KSet n k := ⟨Finset.univ.image a, image_card_of_injective ha⟩
    have hsum : ∑ S : KSet n k,
        (if Function.Injective a ∧ Finset.univ.image a = S.1 then (1 : ℚ) else 0) *
        (if Function.Injective b ∧ Finset.univ.image b = S.1ᶜ then 1 else 0) =
        if Function.Injective b ∧ Finset.univ.image b = S0.1ᶜ then 1 else 0 := by
      rw [Finset.sum_eq_single S0]
      · simp [ha, S0]
      · intro S _ hne
        have hval : Finset.univ.image a ≠ S.1 := fun h => hne (Subtype.ext h.symm)
        simp [hval]
      · intro h; exact (h (Finset.mem_univ S0)).elim
    rw [hsum]
    simp only [injective_append_iff, ha, true_and, S0]
  · have hfalse : ¬ Function.Injective (Fin.append a b) := by
      rw [injective_append_iff]; exact fun h => ha h.1
    simp [ha, hfalse]

noncomputable def P_perm (n k : ℕ) : Matrix (KSet n k) (Fin k → Fin n) ℚ :=
  Matrix.of fun S a => if a = canonA S then 1 else 0

noncomputable def Q_perm (n k : ℕ) : Matrix (Fin (n - k) → Fin n) (KSet n k) ℚ :=
  Matrix.of fun b T => if b = canonB T then 1 else 0

lemma selector_permN (n k : ℕ) :
    P_perm n k * permN n k * Q_perm n k = 1 := by
  ext S T
  simp only [Matrix.mul_apply, P_perm, Q_perm, permN, Matrix.of_apply, Matrix.one_apply]
  have hinner : ∀ b : Fin (n - k) → Fin n, (∑ a : Fin k → Fin n,
      (if a = canonA S then (1 : ℚ) else 0) *
      (if Function.Injective (Fin.append a b) then 1 else 0)) =
      if Function.Injective (Fin.append (canonA S) b) then 1 else 0 := by
    intro b
    rw [Finset.sum_eq_single (canonA S)]
    · simp
    · intro a _ ha; simp [ha]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hinner]
  rw [Finset.sum_eq_single (canonB T)]
  · simp only [↓reduceIte, mul_one, injective_append_iff,
      canonA_injective, canonB_injective, canonA_image, canonB_image, true_and]
    by_cases hST : S = T
    · subst hST; simp
    · have hne : T.1ᶜ ≠ S.1ᶜ := fun h => hST (Subtype.ext (compl_injective h).symm)
      simp [hST, hne]
  · intro b _ hb; simp [hb]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma rank_eq_of_factor {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
    (M : Matrix α β ℚ) (L : Matrix α γ ℚ) (R : Matrix γ β ℚ)
    (P : Matrix γ α ℚ) (Q : Matrix β γ ℚ)
    (hLR : M = L * R) (hPQ : P * M * Q = 1) :
    M.rank = Fintype.card γ := by
  apply le_antisymm
  · rw [hLR]
    exact (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)
  · calc Fintype.card γ
        = (1 : Matrix γ γ ℚ).rank := Matrix.rank_one.symm
      _ = (P * M * Q).rank := by rw [hPQ]
      _ ≤ (P * M).rank := Matrix.rank_mul_le_left _ _
      _ ≤ M.rank := Matrix.rank_mul_le_right _ _

theorem permN_rank (n k : ℕ) : (permN n k).rank = Nat.choose n k := by
  rw [← card_KSet n k]
  exact rank_eq_of_factor (permN n k) (L_perm n k) (R_perm n k) (P_perm n k) (Q_perm n k)
    (permN_eq_mul n k) (selector_permN n k)

/-! ### Cayley determinant cut rank -/

noncomputable def L_det (n k : ℕ) : Matrix (Fin k → Fin n) (KSet n k) ℚ :=
  Matrix.of fun a S =>
    if Function.Injective a ∧ Finset.univ.image a = S.1 then
      (-1 : ℚ) ^ (invCount a + setCross S.1)
    else 0

noncomputable def R_det (n k : ℕ) : Matrix (KSet n k) (Fin (n - k) → Fin n) ℚ :=
  Matrix.of fun S b =>
    if Function.Injective b ∧ Finset.univ.image b = S.1ᶜ then
      (-1 : ℚ) ^ (invCount b)
    else 0

lemma detN_eq_mul (n k : ℕ) : detN n k = L_det n k * R_det n k := by
  ext a b
  simp only [detN, L_det, R_det, Matrix.mul_apply, Matrix.of_apply]
  by_cases ha : Function.Injective a
  · let S0 : KSet n k := ⟨Finset.univ.image a, image_card_of_injective ha⟩
    have hsum : ∑ S : KSet n k,
        (if Function.Injective a ∧ Finset.univ.image a = S.1 then (-1 : ℚ) ^ (invCount a + setCross S.1) else 0) *
        (if Function.Injective b ∧ Finset.univ.image b = S.1ᶜ then (-1 : ℚ) ^ (invCount b) else 0) =
        (-1 : ℚ) ^ (invCount a + setCross S0.1) *
        (if Function.Injective b ∧ Finset.univ.image b = S0.1ᶜ then (-1 : ℚ) ^ (invCount b) else 0) := by
      rw [Finset.sum_eq_single S0]
      · simp [ha, S0]
      · intro S _ hne
        have hval : Finset.univ.image a ≠ S.1 := fun h => hne (Subtype.ext h.symm)
        simp [hval]
      · intro h; exact (h (Finset.mem_univ S0)).elim
    rw [hsum]
    by_cases hcond : Function.Injective b ∧ Finset.univ.image b = S0.1ᶜ
    · have hab : Function.Injective (Fin.append a b) :=
        (injective_append_iff a b).mpr ⟨ha, hcond.1, hcond.2⟩
      simp only [hab, hcond.1, hcond.2, and_self, ↓reduceIte]
      have hinv : (Finset.univ.filter fun p : Fin (k + (n - k)) × Fin (k + (n - k)) ↦
          p.1.val + 1 ≤ p.2.val ∧
          (Fin.append a b p.2).val + 1 ≤ (Fin.append a b p.1).val).card =
          invCount a + invCount b + setCross S0.1 := by
        change invCount (Fin.append a b) = _
        rw [invCount_append, crossInv_eq_setCross ha hcond.1 hcond.2]
      rw [hinv, ← pow_add]
      congr 1
      omega
    · have hab : ¬ Function.Injective (Fin.append a b) := by
        rw [injective_append_iff]
        exact fun h => hcond ⟨h.2.1, h.2.2⟩
      simp [hab, hcond]
  · have hab : ¬ Function.Injective (Fin.append a b) := by
      rw [injective_append_iff]; exact fun h => ha h.1
    simp [ha, hab]

noncomputable def P_det (n k : ℕ) : Matrix (KSet n k) (Fin k → Fin n) ℚ :=
  Matrix.of fun S a =>
    if a = canonA S then (-1 : ℚ) ^ (invCount (canonA S) + setCross S.1) else 0

noncomputable def Q_det (n k : ℕ) : Matrix (Fin (n - k) → Fin n) (KSet n k) ℚ :=
  Matrix.of fun b T =>
    if b = canonB T then (-1 : ℚ) ^ (invCount (canonB T)) else 0

lemma neg_one_pow_sq (m : ℕ) : (-1 : ℚ) ^ m * (-1 : ℚ) ^ m = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

lemma selector_detN (n k : ℕ) :
    P_det n k * detN n k * Q_det n k = 1 := by
  ext S T
  simp only [Matrix.mul_apply, P_det, Q_det, detN_eq_mul n k, L_det, R_det, Matrix.of_apply, Matrix.one_apply]
  have hinner : ∀ b : Fin (n - k) → Fin n, (∑ a : Fin k → Fin n,
      (if a = canonA S then (-1 : ℚ) ^ (invCount (canonA S) + setCross S.1) else 0) *
      (∑ U : KSet n k,
        (if Function.Injective a ∧ Finset.univ.image a = U.1 then (-1 : ℚ) ^ (invCount a + setCross U.1) else 0) *
        (if Function.Injective b ∧ Finset.univ.image b = U.1ᶜ then (-1 : ℚ) ^ (invCount b) else 0))) =
      if Function.Injective b ∧ Finset.univ.image b = S.1ᶜ then (-1 : ℚ) ^ (invCount b) else 0 := by
    intro b
    rw [Finset.sum_eq_single (canonA S)]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single S]
      · simp only [canonA_injective, canonA_image, and_self, ↓reduceIte]
        rw [← mul_assoc, neg_one_pow_sq, one_mul]
      · intro U _ hne
        have hval : Finset.univ.image (canonA S) ≠ U.1 := by
          rw [canonA_image]; exact fun h => hne (Subtype.ext h.symm)
        simp [hval]
      · intro h; exact (h (Finset.mem_univ S)).elim
    · intro a _ ha; simp [ha]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hinner]
  rw [Finset.sum_eq_single (canonB T)]
  · simp only [↓reduceIte, canonB_injective, canonB_image, true_and]
    by_cases hST : S = T
    · subst hST
      simp only [↓reduceIte, neg_one_pow_sq]
    · have hne : T.1ᶜ ≠ S.1ᶜ := fun h => hST (Subtype.ext (compl_injective h).symm)
      simp [hST, hne]
  · intro b _ hb; simp [hb]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem detN_rank (n k : ℕ) : (detN n k).rank = Nat.choose n k := by
  rw [← card_KSet n k]
  exact rank_eq_of_factor (detN n k) (L_det n k) (R_det n k) (P_det n k) (Q_det n k)
    (detN_eq_mul n k) (selector_detN n k)

/-! ### Exact hub statement `6ac576978882` (NISAN-N4) -/

set_option linter.unusedVariables false in
theorem hub_6ac576978882 :
    let permN : (n k : ℕ) → Matrix (Fin k → Fin n) (Fin (n - k) → Fin n) ℚ :=
      fun n k ↦ Matrix.of fun a b ↦ if Function.Injective (Fin.append a b) then 1 else 0;
    let detN : (n k : ℕ) → Matrix (Fin k → Fin n) (Fin (n - k) → Fin n) ℚ :=
      fun n k ↦ Matrix.of fun a b ↦
        if Function.Injective (Fin.append a b) then
          (-1 : ℚ) ^ (Finset.univ.filter fun p : Fin (k + (n - k)) × Fin (k + (n - k)) ↦
            p.1.val + 1 ≤ p.2.val ∧
            (Fin.append a b p.2).val + 1 ≤ (Fin.append a b p.1).val).card
        else 0;
    (permN 4 1).rank = 4 ∧ (permN 4 2).rank = 6 ∧ (permN 4 3).rank = 4 ∧
    (detN 4 1).rank = 4 ∧ (detN 4 2).rank = 6 ∧ (detN 4 3).rank = 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact permN_rank 4 1
  · exact permN_rank 4 2
  · exact permN_rank 4 3
  · exact detN_rank 4 1
  · exact detN_rank 4 2
  · exact detN_rank 4 3

/-! ### Break tests -/

/-- Break 1: a row with a repeated entry is identically zero in `permN 4 2`. -/
theorem break_permN_non_injective_row_zero (b : Fin 2 → Fin 4) :
    permN 4 2 ![0, 0] b = 0 := by
  unfold permN
  simp only [Matrix.of_apply]
  have h : ¬ Function.Injective (Fin.append (![0, 0] : Fin 2 → Fin 4) b) := by
    intro hinj
    have h01 : Fin.append (![0, 0] : Fin 2 → Fin 4) b (Fin.castAdd 2 0) =
        Fin.append (![0, 0] : Fin 2 → Fin 4) b (Fin.castAdd 2 1) := by
      rw [Fin.append_left, Fin.append_left]
      rfl
    have hne := hinj h01
    have hval := congrArg Fin.val hne
    simp at hval
  simp [h]

/-- Break 2: swapping two entries of `a` flips the sign in `detN 4 2` (whereas `permN 4 2` stays `1`). -/
theorem break_detN_sign_flip :
    detN 4 2 ![0, 1] ![2, 3] = 1 ∧
    detN 4 2 ![1, 0] ![2, 3] = -1 ∧
    permN 4 2 ![1, 0] ![2, 3] = 1 := by
  have hinj1 : Function.Injective (Fin.append (![0, 1] : Fin 2 → Fin 4) ![2, 3]) := by
    decide
  have hinj2 : Function.Injective (Fin.append (![1, 0] : Fin 2 → Fin 4) ![2, 3]) := by
    decide
  have hinv1 : (Finset.univ.filter fun p : Fin (2 + (4 - 2)) × Fin (2 + (4 - 2)) ↦
      p.1.val + 1 ≤ p.2.val ∧
      (Fin.append (![0, 1] : Fin 2 → Fin 4) ![2, 3] p.2).val + 1 ≤
      (Fin.append (![0, 1] : Fin 2 → Fin 4) ![2, 3] p.1).val).card = 0 := by
    decide
  have hinv2 : (Finset.univ.filter fun p : Fin (2 + (4 - 2)) × Fin (2 + (4 - 2)) ↦
      p.1.val + 1 ≤ p.2.val ∧
      (Fin.append (![1, 0] : Fin 2 → Fin 4) ![2, 3] p.2).val + 1 ≤
      (Fin.append (![1, 0] : Fin 2 → Fin 4) ![2, 3] p.1).val).card = 1 := by
    decide
  refine ⟨?_, ?_, ?_⟩
  · unfold detN; simp only [Matrix.of_apply, hinj1, ↓reduceIte]; rw [hinv1]; norm_num
  · unfold detN; simp only [Matrix.of_apply, hinj2, ↓reduceIte]; rw [hinv2]; norm_num
  · unfold permN; simp only [Matrix.of_apply, hinj2, ↓reduceIte]

end KBL.NisanCutRank
