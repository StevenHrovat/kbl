import Mathlib

/-!
# SignedToggleWalshNecessity: Walsh diagonalization of the signed toggle operator and the
"only if" direction of the antipodal odd-lcm law (KBL toolkit, brick 2mx)

Need evidence: pnp hub row `a1c29151ab17` (prove drafted L3 t2 r1 180p, owner `lead-equal`,
parent `ad2907cc32d4`):
- Ask: "Certify for every odd natural d, arbitrary sign pattern s : Fin d -> Bool, and integer m
  that m times the antipodal two-point indicator lies in the image of the signed toggle operator on
  antipodally invariant Z-valued cube functions iff the lcm of all odd integers up to d divides m."
- Feeds: "Proves the exact all-odd-d odd-lcm MGI annihilation law over every commutative ring
  conceptually."

DMP / PDL IM frame (verbose IM):
- SAY: On the cube `Fin d → Bool`, the signed toggle operator sends `f` to
  `x ↦ ∑ i, ε_i f(x with bit i flipped)`, `ε_i = ±1` from the sign pattern `s`.
  Every Walsh character `χ_S` is an eigenvector with eigenvalue `λ_S = ∑ i, ε_i (-1)^{S i}`.
  If `d` is odd then `λ_S` is odd, and if `S` has even weight then `χ_S` is antipodally
  invariant. Pairing an antipodally invariant preimage of `m (δ_0 + δ_1)` against such a
  `χ_S` gives `λ_S ∣ 2m`, hence `λ_S ∣ m`. Every odd `j ≤ d` occurs as `±λ_S`
  for an even-weight `S`, so the lcm of the odd integers up to `d` divides `m`.
- COUNT: `λ_S = d - 2 N` with `N` the number of coordinates where `ε_i (-1)^{S i} = -1`;
  the weight parity of the `S` realizing a given negative set of size `k` is `k + |B|` mod 2,
  and `d - k` has the opposite parity because `d` is odd, so one of `k`, `d - k` is realized
  by an even-weight `S`, and `|d - 2(d - k)| = |d - 2k|`.
- WHY-LINKS:
  1. `chi_flip`: flipping bit `i` multiplies `χ_S` by `(-1)^{S i}`.
  2. `toggle_chi`: `T χ_S = λ_S χ_S`.
  3. `odd_lam`: `d` odd gives `λ_S` odd.
  4. `chi_antipode`: even weight gives `χ_S (x̄) = χ_S x`.
  5. `pair_toggle`: `∑ x, χ_S x · T f x = λ_S ∑ x, χ_S x · f x` (reindex by the flip).
  6. `pair_indicator`: the right-hand side pairs to `2m` for even-weight `S`.
  7. `lam_dvd`: `λ_S ∣ m` for every even-weight `S`.
  8. `exists_even_lam`: every odd `j ≤ d` is `±λ_S` for an even-weight `S`.
  9. `necessity`: the "only if" direction of the hub statement.
- NOT PROVED HERE: the "if" direction (constructing an antipodally invariant integral preimage).
- BREAK: `break_even_d` (for even `d = 2`, `λ` can be even, so odd `d` is needed for
  `λ_S` odd), `break_odd_weight` (`χ` of odd weight is not antipodally invariant).
- Block check: Mathlib only; no hub imports; no ETM/vII/vBox/vAPI claimed. Created with AI assistance.
-/

namespace KBL.SignedToggleWalshNecessity

open Finset

/-- `(-1)^b` as an integer. -/
def sgn (b : Bool) : ℤ := if b then -1 else 1

/-- The Walsh character `χ_S x = ∏ i, (-1)^{S i ∧ x i}`. -/
def chi {d : ℕ} (S x : Fin d → Bool) : ℤ := ∏ i, sgn (S i && x i)

/-- Flip bit `i` of `x`. -/
def flip {d : ℕ} (i : Fin d) (x : Fin d → Bool) : Fin d → Bool :=
  fun j => if j = i then !(x j) else x j

/-- The antipode `x ↦ x̄`. -/
def antipode {d : ℕ} (x : Fin d → Bool) : Fin d → Bool := fun i => !(x i)

/-- The sign `ε_i = -1` if `s i`, else `+1`. -/
def eps {d : ℕ} (s : Fin d → Bool) (i : Fin d) : ℤ := sgn (s i)

/-- The signed toggle operator `(T f) x = ∑ i, ε_i f(flip i x)`. -/
def toggle {d : ℕ} (s : Fin d → Bool) (f : (Fin d → Bool) → ℤ) (x : Fin d → Bool) : ℤ :=
  ∑ i, eps s i * f (flip i x)

/-- The Walsh eigenvalue `λ_S = ∑ i, ε_i (-1)^{S i}`. -/
def lam {d : ℕ} (s S : Fin d → Bool) : ℤ := ∑ i, eps s i * sgn (S i)

/-- The weight (number of `true` coordinates) of `S`. -/
def wt {d : ℕ} (S : Fin d → Bool) : ℕ := (univ.filter fun i => S i = true).card

/-- The antipodal two-point indicator `δ_0 + δ_1`, scaled by `m`. -/
def antiIndicator {d : ℕ} (m : ℤ) (x : Fin d → Bool) : ℤ :=
  (if x = (fun _ => false) then m else 0) + (if x = (fun _ => true) then m else 0)

theorem sgn_not (b : Bool) : sgn (!b) = - sgn b := by
  cases b <;> rfl

theorem flip_flip {d : ℕ} (i : Fin d) (x : Fin d → Bool) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i
  · simp [flip, h]
  · simp [flip, h]

/-- Flipping bit `i` multiplies `χ_S` by `(-1)^{S i}`. -/
theorem chi_flip {d : ℕ} (S x : Fin d → Bool) (i : Fin d) :
    chi S (flip i x) = sgn (S i) * chi S x := by
  unfold chi
  rw [← Finset.mul_prod_erase univ (fun j => sgn (S j && flip i x j)) (mem_univ i),
    ← Finset.mul_prod_erase univ (fun j => sgn (S j && x j)) (mem_univ i)]
  have hrest : ∏ j ∈ univ.erase i, sgn (S j && flip i x j) =
      ∏ j ∈ univ.erase i, sgn (S j && x j) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [flip, hji]
  rw [hrest]
  have hi : flip i x i = !(x i) := by simp [flip]
  rw [hi]
  cases hS : S i <;> cases hx : x i <;> simp [sgn]

/-- Every Walsh character is an eigenvector of the signed toggle operator. -/
theorem toggle_chi {d : ℕ} (s S x : Fin d → Bool) :
    toggle s (chi S) x = lam s S * chi S x := by
  unfold toggle lam
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [chi_flip]
  ring

theorem odd_sgn (b : Bool) : Odd (sgn b) := by
  cases b
  · exact ⟨0, by simp [sgn]⟩
  · exact ⟨-1, by simp [sgn]⟩

/-- A sum of odd integers over an odd-cardinality index set is odd. -/
theorem odd_sum_odd {ι : Type*} [Fintype ι] (g : ι → ℤ) (hg : ∀ i, Odd (g i))
    (hc : Odd (Fintype.card ι)) : Odd (∑ i, g i) := by
  have hsplit : ∑ i, g i = (∑ i, (g i - 1)) + ∑ _i : ι, (1 : ℤ) := by
    rw [← Finset.sum_add_distrib]
    simp
  have heven : Even (∑ i, (g i - 1)) := by
    apply Finset.even_sum
    intro i _
    exact (hg i).sub_odd odd_one
  have hcard : Odd (∑ _i : ι, (1 : ℤ)) := by
    simpa using hc
  rw [hsplit]
  exact heven.add_odd hcard

/-- For odd `d`, every Walsh eigenvalue is odd. -/
theorem odd_lam {d : ℕ} (hd : Odd d) (s S : Fin d → Bool) : Odd (lam s S) := by
  apply odd_sum_odd
  · intro i
    exact (odd_sgn (s i)).mul (odd_sgn (S i))
  · simpa using hd

theorem chi_false {d : ℕ} (S : Fin d → Bool) : chi S (fun _ => false) = 1 := by
  simp [chi, sgn]

/-- `χ_S` at the all-true point is `(-1)^{wt S}`. -/
theorem chi_true {d : ℕ} (S : Fin d → Bool) : chi S (fun _ => true) = (-1) ^ wt S := by
  unfold chi wt
  simp only [Bool.and_true]
  have hs : ∀ i, sgn (S i) = if S i = true then (-1 : ℤ) else 1 := fun i => rfl
  simp_rw [hs]
  rw [Finset.prod_ite]
  simp [Finset.prod_const]

theorem chi_antipode_pt {d : ℕ} (S x : Fin d → Bool) :
    chi S (antipode x) = chi S x * chi S (fun _ => true) := by
  unfold chi antipode
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases hS : S i <;> cases hx : x i <;> simp [sgn]

/-- An even-weight character is antipodally invariant. -/
theorem chi_antipode {d : ℕ} (S : Fin d → Bool) (hS : Even (wt S)) (x : Fin d → Bool) :
    chi S (antipode x) = chi S x := by
  rw [chi_antipode_pt, chi_true, hS.neg_one_pow, mul_one]

/-- Pairing against `χ_S` turns the toggle operator into multiplication by `λ_S`. -/
theorem pair_toggle {d : ℕ} (s S : Fin d → Bool) (f : (Fin d → Bool) → ℤ) :
    ∑ x, chi S x * toggle s f x = lam s S * ∑ x, chi S x * f x := by
  have step : ∀ i : Fin d, ∑ x, chi S x * f (flip i x) =
      sgn (S i) * ∑ y, chi S y * f y := by
    intro i
    have h := Fintype.sum_bijective (flip i) (Function.Involutive.bijective (flip_flip i))
      (fun y => chi S (flip i y) * f (flip i (flip i y)))
      (fun x => chi S x * f (flip i x)) (fun y => rfl)
    rw [← h, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [flip_flip, chi_flip]
    ring
  calc ∑ x, chi S x * toggle s f x
      = ∑ x, ∑ i, eps s i * (chi S x * f (flip i x)) := by
        apply Finset.sum_congr rfl
        intro x _
        unfold toggle
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ = ∑ i, ∑ x, eps s i * (chi S x * f (flip i x)) := Finset.sum_comm
    _ = ∑ i, eps s i * (sgn (S i) * ∑ y, chi S y * f y) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.mul_sum, step]
    _ = lam s S * ∑ y, chi S y * f y := by
        unfold lam
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring

theorem false_ne_true {d : ℕ} (hd : 0 < d) :
    ((fun _ => false) : Fin d → Bool) ≠ (fun _ => true) := by
  intro h
  have := congrFun h ⟨0, hd⟩
  simp at this

/-- The two-point indicator pairs with an even-weight character to `2m`. -/
theorem pair_indicator {d : ℕ} (hd : 0 < d) (S : Fin d → Bool) (hS : Even (wt S)) (m : ℤ) :
    ∑ x, chi S x * antiIndicator m x = 2 * m := by
  have hne := false_ne_true hd
  have key : ∀ x : Fin d → Bool, chi S x * antiIndicator m x =
      (if x = (fun _ => false) then chi S x * m else 0) +
      (if x = (fun _ => true) then chi S x * m else 0) := by
    intro x
    unfold antiIndicator
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun x _ => key x), Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [chi_false, chi_true, hS.neg_one_pow]
  ring

/-- If `m (δ_0 + δ_1)` is `T f` for an antipodally invariant `f`, then every even-weight
Walsh eigenvalue divides `m`. -/
theorem lam_dvd {d : ℕ} (hd : Odd d) (s S : Fin d → Bool) (hS : Even (wt S)) (m : ℤ)
    (f : (Fin d → Bool) → ℤ)
    (hf : ∀ x, toggle s f x = antiIndicator m x) : lam s S ∣ m := by
  have hd0 : 0 < d := hd.pos
  have hpair : lam s S * ∑ x, chi S x * f x = 2 * m := by
    rw [← pair_toggle, ← pair_indicator hd0 S hS m]
    apply Finset.sum_congr rfl
    intro x _
    rw [hf]
  have h2 : lam s S ∣ 2 * m := ⟨_, hpair.symm⟩
  have hodd := odd_lam hd s S
  have hcop : IsCoprime (lam s S) 2 := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨1, -k, by rw [hk]; ring⟩
  exact hcop.dvd_of_dvd_mul_left h2


/-- The character whose negative contributions `ε_i (-1)^{S i}` sit exactly on `K`. -/
def realize {d : ℕ} (s : Fin d → Bool) (K : Finset (Fin d)) : Fin d → Bool :=
  fun i => if s i then decide (i ∉ K) else decide (i ∈ K)

theorem contrib_realize {d : ℕ} (s : Fin d → Bool) (K : Finset (Fin d)) (i : Fin d) :
    eps s i * sgn (realize s K i) = if i ∈ K then -1 else 1 := by
  unfold eps realize sgn
  by_cases hs : s i <;> by_cases hK : i ∈ K <;> simp [hs, hK]

/-- `λ_S = d - 2 N`, with `N` the number of negative contributions. -/
theorem lam_eq {d : ℕ} (s S : Fin d → Bool) :
    lam s S = d - 2 * ((univ.filter fun i => eps s i * sgn (S i) = -1).card : ℤ) := by
  have key : ∀ i : Fin d, eps s i * sgn (S i) =
      1 - 2 * (if eps s i * sgn (S i) = -1 then (1 : ℤ) else 0) := by
    intro i
    have hpm : eps s i * sgn (S i) = 1 ∨ eps s i * sgn (S i) = -1 := by
      unfold eps sgn; cases s i <;> cases S i <;> simp
    rcases hpm with h | h <;> simp [h]
  unfold lam
  rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [Finset.sum_boole]

theorem neg_realize {d : ℕ} (s : Fin d → Bool) (K : Finset (Fin d)) :
    (univ.filter fun i => eps s i * sgn (realize s K i) = -1) = K := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, contrib_realize]
  by_cases hK : i ∈ K <;> simp [hK]

theorem lam_realize {d : ℕ} (s : Fin d → Bool) (K : Finset (Fin d)) :
    lam s (realize s K) = d - 2 * (K.card : ℤ) := by
  rw [lam_eq, neg_realize]

/-- The weight of `realize s K` has the parity of `|K| + |B|`, `B = {i | s i}`. -/
theorem wt_realize_mod {d : ℕ} (s : Fin d → Bool) (K : Finset (Fin d)) :
    wt (realize s K) % 2 = (K.card + (univ.filter fun i => s i = true).card) % 2 := by
  set B := univ.filter fun i => s i = true with hB
  have hwt : (univ.filter fun i => realize s K i = true) =
      (K \ B) ∪ (B \ K) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_sdiff, hB]
    unfold realize
    by_cases hs : s i <;> by_cases hK : i ∈ K <;> simp [hs, hK]
  have hdisj : Disjoint (K \ B) (B \ K) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hi').1
  have h1 : (K \ B).card + (K ∩ B).card = K.card := Finset.card_sdiff_add_card_inter K B
  have h2 : (B \ K).card + (B ∩ K).card = B.card := Finset.card_sdiff_add_card_inter B K
  rw [Finset.inter_comm B K] at h2
  unfold wt
  rw [hwt, Finset.card_union_of_disjoint hdisj]
  omega

/-- Every odd `j` with `j ≤ d` is `±λ_S` for some even-weight `S`. -/
theorem exists_even_lam {d : ℕ} (hd : Odd d) (s : Fin d → Bool) (j : ℕ) (hj : Odd j)
    (hjd : j ≤ d) : ∃ S : Fin d → Bool, Even (wt S) ∧ (lam s S = j ∨ lam s S = -(j : ℤ)) := by
  have hde : d % 2 = 1 := Nat.odd_iff.mp hd
  have hje : j % 2 = 1 := Nat.odd_iff.mp hj
  -- k = (d - j) / 2
  set k := (d - j) / 2 with hk
  have hkd : 2 * k = d - j := by omega
  have hkle : k ≤ d := by omega
  -- a set of size k
  obtain ⟨K, -, hK⟩ : ∃ K ⊆ (univ : Finset (Fin d)), K.card = k :=
    Finset.exists_subset_card_eq (by simp; exact hkle)
  obtain ⟨K', -, hK'⟩ : ∃ K' ⊆ (univ : Finset (Fin d)), K'.card = d - k :=
    Finset.exists_subset_card_eq (by simp)
  have hlamK : lam s (realize s K) = j := by
    rw [lam_realize, hK]; omega
  have hlamK' : lam s (realize s K') = -(j : ℤ) := by
    rw [lam_realize, hK']
    have : ((d - k : ℕ) : ℤ) = d - k := by omega
    rw [this]; omega
  have hp := wt_realize_mod s K
  have hp' := wt_realize_mod s K'
  rw [hK] at hp
  rw [hK'] at hp'
  -- exactly one of k, d - k has the parity making the weight even
  by_cases he : Even (wt (realize s K))
  · exact ⟨realize s K, he, Or.inl hlamK⟩
  · refine ⟨realize s K', ?_, Or.inr hlamK'⟩
    rw [Nat.even_iff] at he ⊢
    rw [Nat.odd_iff] at hd
    omega

/-- **Necessity** ("only if") for hub row `a1c29151ab17`: if `m (δ_0 + δ_1)` is the signed
toggle of an antipodally invariant integer function, then the lcm of all odd integers up to `d`
divides `m`. (Antipodal invariance of `f` is not needed for this direction.) -/
theorem necessity {d : ℕ} (hd : Odd d) (s : Fin d → Bool) (m : ℤ)
    (h : ∃ f : (Fin d → Bool) → ℤ, (∀ x, f (antipode x) = f x) ∧
      ∀ x, toggle s f x = antiIndicator m x) :
    ((Finset.range (d + 1)).filter (fun j => j % 2 = 1)).lcm (fun j => (j : ℤ)) ∣ m := by
  obtain ⟨f, -, hf⟩ := h
  apply Finset.lcm_dvd
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_range] at hj
  have hjo : Odd j := Nat.odd_iff.mpr hj.2
  obtain ⟨S, hS, hlam⟩ := exists_even_lam hd s j hjo (by omega)
  have hdvd := lam_dvd hd s S hS m f hf
  rcases hlam with h1 | h1
  · rw [h1] at hdvd; exact hdvd
  · rw [h1] at hdvd; exact (neg_dvd).mp hdvd

/-- Break test: for even `d = 2`, the eigenvalue can be even (`λ = 0`), so odd `d` is needed. -/
theorem break_even_d :
    lam (fun _ => false) (fun i : Fin 2 => decide (i = 0)) = 0 := by
  decide

/-- Break test: an odd-weight character is not antipodally invariant. -/
theorem break_odd_weight :
    chi (fun _ : Fin 1 => true) (antipode (fun _ => false)) ≠
      chi (fun _ : Fin 1 => true) (fun _ => false) := by
  decide

end KBL.SignedToggleWalshNecessity
