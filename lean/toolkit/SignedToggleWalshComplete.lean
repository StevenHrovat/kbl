import Mathlib

/-!
# SignedToggleWalshComplete: Full iff for the signed toggle antipodal odd-lcm law
(KBL toolkit, brick 2mz; completes brick 2mx `SignedToggleWalshNecessity.lean`)

Need evidence: pnp hub row `a1c29151ab17` (prove drafted L3 t2 r1 180p, owner `lead-equal`,
parent `ad2907cc32d4`):
- Ask: "Certify for every odd natural d, arbitrary sign pattern s : Fin d -> Bool, and integer m
  that m times the antipodal two-point indicator lies in the image of the signed toggle operator on
  antipodally invariant Z-valued cube functions iff the lcm of all odd integers up to d divides m."
- Feeds: "Proves the exact all-odd-d odd-lcm MGI annihilation law over every commutative ring
  conceptually."

DMP / PDL IM frame (verbose IM):
- SAY: On the cube `Fin d → Bool`, the signed toggle operator `T` sends `f` to
  `x ↦ ∑ i, ε_i f(flip i x)` with `ε_i = (-1)^{s i}`. Brick `2mx` proved the "only if"
  direction via Walsh eigenvectors `χ_S`. Here we prove the "if" direction and the full
  equivalence `hub_a1c29151ab17`: when `oddLcm d ∣ m`, every Walsh eigenvalue `λ_S` is odd with
  `|λ_S| ≤ d`, so `λ_S ∣ m`. Summing `(m / λ_S) χ_S` over even-weight `S` gives an antipodally
  invariant integral preimage of `2^{d-1} m (δ_0 + δ_1)`. Because `d` is odd, `T² f ≡ f (mod 2)`
  (diagonal terms sum to `d · f x`; off-diagonal pairs `(i, j)` and `(j, i)` match by
  commutativity of bit flips), so `2 ∣ T f` forces `2 ∣ f`, yielding an integral 2-adic descent
  that divides out `2^{d-1}` while preserving antipodal invariance.
- COUNT: `∑_{S even wt} χ_S x = 2^{d-1} (δ_0 x + δ_1 x)` (by `Fintype.prod_sum` on `χ_S x` and
  `χ_S (x̄)`), `d - 1` halving steps in `descend_pow_two`.
- WHY-LINKS:
  1. `lam_dvd_oddLcm`: for odd `d`, every `λ_S` divides `lcm {odd j ≤ d}`.
  2. `sum_chi_eq` & `sum_even_chi_eq`: Walsh orthogonality on the full cube and even-weight half.
  3. `walsh_synthesis`: antipodally invariant `g` with `T g = 2^{d-1} · antiIndicator m`.
  4. `toggle_sq_mod_two`: `2 ∣ T (T f) x - f x` for odd `d`.
  5. `descend_step` & `descend_pow_two`: integral 2-adic descent preserving antipodal invariance.
  6. `sufficiency` & `necessity` → `hub_a1c29151ab17`: exact hub `↔` statement.
- BREAK: `break_even_d_sq_mod_two` (for even `d = 2`, `T² δ_0 ≡ 0 ≢ δ_0 (mod 2)`, so odd `d`
  is necessary for the 2-adic descent) and `break_non_divisible_m` (for `d = 3, m = 1`, `3 ∤ 1`
  so no antipodally invariant preimage exists).
- Block check: Mathlib only; no hub imports; no ETM/vII/vBox/vAPI claimed. Created with AI assistance.
-/

namespace KBL.SignedToggleWalshComplete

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

/-- The lcm of all odd integers up to `d`. -/
def oddLcm (d : ℕ) : ℤ :=
  ((Finset.range (d + 1)).filter (fun j => j % 2 = 1)).lcm (fun j => (j : ℤ))

theorem flip_flip {d : ℕ} (i : Fin d) (x : Fin d → Bool) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i <;> simp [flip, h]

theorem flip_comm {d : ℕ} (i j : Fin d) (x : Fin d → Bool) :
    flip i (flip j x) = flip j (flip i x) := by
  by_cases hij : i = j
  · subst hij; rfl
  · funext k
    by_cases hi : k = i <;> by_cases hj : k = j <;> simp [flip, hi, hj, hij, Ne.symm hij]

theorem eps_sq {d : ℕ} (s : Fin d → Bool) (i : Fin d) : eps s i * eps s i = 1 := by
  unfold eps sgn
  cases s i <;> simp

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

theorem odd_lam {d : ℕ} (hd : Odd d) (s S : Fin d → Bool) : Odd (lam s S) := by
  apply odd_sum_odd
  · intro i
    exact (odd_sgn (s i)).mul (odd_sgn (S i))
  · simpa using hd

theorem chi_false {d : ℕ} (S : Fin d → Bool) : chi S (fun _ => false) = 1 := by
  simp [chi, sgn]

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

theorem chi_antipode {d : ℕ} (S : Fin d → Bool) (hS : Even (wt S)) (x : Fin d → Bool) :
    chi S (antipode x) = chi S x := by
  rw [chi_antipode_pt, chi_true, hS.neg_one_pow, mul_one]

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

theorem pair_indicator {d : ℕ} (S : Fin d → Bool) (hS : Even (wt S)) (m : ℤ) :
    ∑ x, chi S x * antiIndicator m x = 2 * m := by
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

theorem lam_dvd {d : ℕ} (hd : Odd d) (s S : Fin d → Bool) (hS : Even (wt S)) (m : ℤ)
    (f : (Fin d → Bool) → ℤ)
    (hf : ∀ x, toggle s f x = antiIndicator m x) : lam s S ∣ m := by
  have hpair : lam s S * ∑ x, chi S x * f x = 2 * m := by
    rw [← pair_toggle, ← pair_indicator S hS m]
    apply Finset.sum_congr rfl
    intro x _
    rw [hf]
  have h2 : lam s S ∣ 2 * m := ⟨_, hpair.symm⟩
  have hodd := odd_lam hd s S
  have hcop : IsCoprime (lam s S) 2 := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨1, -k, by rw [hk]; ring⟩
  exact hcop.dvd_of_dvd_mul_left h2

def realize {d : ℕ} (s : Fin d → Bool) (K : Finset (Fin d)) : Fin d → Bool :=
  fun i => if s i then decide (i ∉ K) else decide (i ∈ K)

theorem contrib_realize {d : ℕ} (s : Fin d → Bool) (K : Finset (Fin d)) (i : Fin d) :
    eps s i * sgn (realize s K i) = if i ∈ K then -1 else 1 := by
  unfold eps realize sgn
  by_cases hs : s i <;> by_cases hK : i ∈ K <;> simp [hs, hK]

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

theorem exists_even_lam {d : ℕ} (hd : Odd d) (s : Fin d → Bool) (j : ℕ) (hj : Odd j)
    (hjd : j ≤ d) : ∃ S : Fin d → Bool, Even (wt S) ∧ (lam s S = j ∨ lam s S = -(j : ℤ)) := by
  have hde : d % 2 = 1 := Nat.odd_iff.mp hd
  have hje : j % 2 = 1 := Nat.odd_iff.mp hj
  set k := (d - j) / 2 with hk
  have hkd : 2 * k = d - j := by omega
  have hkle : k ≤ d := by omega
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
  by_cases he : Even (wt (realize s K))
  · exact ⟨realize s K, he, Or.inl hlamK⟩
  · refine ⟨realize s K', ?_, Or.inr hlamK'⟩
    rw [Nat.even_iff] at he ⊢
    rw [Nat.odd_iff] at hd
    omega

/-- **Necessity** ("only if") for hub row `a1c29151ab17`. -/
theorem necessity {d : ℕ} (hd : Odd d) (s : Fin d → Bool) (m : ℤ)
    (h : ∃ f : (Fin d → Bool) → ℤ, (∀ x, f (antipode x) = f x) ∧
      ∀ x, toggle s f x = antiIndicator m x) :
    oddLcm d ∣ m := by
  obtain ⟨f, -, hf⟩ := h
  unfold oddLcm
  apply Finset.lcm_dvd
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_range] at hj
  have hjo : Odd j := Nat.odd_iff.mpr hj.2
  obtain ⟨S, hS, hlam⟩ := exists_even_lam hd s j hjo (by omega)
  have hdvd := lam_dvd hd s S hS m f hf
  rcases hlam with h1 | h1
  · rw [h1] at hdvd; exact hdvd
  · rw [h1] at hdvd; exact (neg_dvd).mp hdvd

/-! ### Part 2: Sufficiency ("if") via Walsh synthesis + integral 2-adic descent -/

/-- For odd `d`, every Walsh eigenvalue `λ_S` divides `oddLcm d`. -/
theorem lam_dvd_oddLcm {d : ℕ} (hd : Odd d) (s S : Fin d → Bool) :
    lam s S ∣ oddLcm d := by
  have hle : (univ.filter fun i : Fin d => eps s i * sgn (S i) = -1).card ≤ d := by
    calc (univ.filter fun i : Fin d => eps s i * sgn (S i) = -1).card
        ≤ (univ : Finset (Fin d)).card := Finset.card_filter_le _ _
      _ = d := by simp
  have heq := lam_eq s S
  have hodd := odd_lam hd s S
  set j := (lam s S).natAbs
  have hjle : j ≤ d := by omega
  have hjodd : j % 2 = 1 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have hjmem : j ∈ (Finset.range (d + 1)).filter (fun n => n % 2 = 1) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hjodd⟩
  have hdvd1 : (j : ℤ) ∣ oddLcm d := Finset.dvd_lcm hjmem
  have hdvd0 : lam s S ∣ (j : ℤ) := Int.dvd_natAbs.mpr dvd_rfl
  exact dvd_trans hdvd0 hdvd1

/-- Full-cube Walsh orthogonality: `∑_S χ_S x = 2^d δ_0(x)`. -/
theorem sum_chi_eq {d : ℕ} (x : Fin d → Bool) :
    (∑ S : Fin d → Bool, chi S x) = if x = (fun _ => false) then (2 : ℤ) ^ d else 0 := by
  have hprod : (∑ S : Fin d → Bool, chi S x) = ∏ i : Fin d, ∑ b : Bool, sgn (b && x i) := by
    unfold chi
    rw [Fintype.prod_sum (fun (i : Fin d) (b : Bool) => sgn (b && x i))]
  rw [hprod]
  by_cases hx : x = (fun _ => false)
  · subst hx
    simp [sgn]
  · simp only [hx, ↓reduceIte]
    have hex : ∃ i : Fin d, x i = true := by
      by_contra hall
      push Not at hall
      apply hx
      funext i
      cases h : x i
      · rfl
      · exact absurd h (hall i)
    obtain ⟨i, hi⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi, sgn]

/-- Even-weight Walsh orthogonality: `∑_{even wt S} χ_S x = 2^{d-1} (δ_0(x) + δ_1(x))`. -/
theorem sum_even_chi_eq {d : ℕ} (hd : 0 < d) (x : Fin d → Bool) :
    (∑ S ∈ univ.filter (fun S : Fin d → Bool => Even (wt S)), chi S x) =
      (2 : ℤ) ^ (d - 1) *
        ((if x = (fun _ => false) then (1 : ℤ) else 0) +
         (if x = (fun _ => true) then (1 : ℤ) else 0)) := by
  have h1 : (2 : ℤ) * (∑ S ∈ univ.filter (fun S : Fin d → Bool => Even (wt S)), chi S x) =
      ∑ S : Fin d → Bool, (1 + (-1 : ℤ) ^ wt S) * chi S x := by
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro S _
    by_cases hS : Even (wt S)
    · simp [hS, hS.neg_one_pow]
    · simp [hS, (Nat.not_even_iff_odd.mp hS).neg_one_pow]
  have h2 : (∑ S : Fin d → Bool, (1 + (-1 : ℤ) ^ wt S) * chi S x) =
      (∑ S : Fin d → Bool, chi S x) + (∑ S : Fin d → Bool, chi S (antipode x)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    rw [chi_antipode_pt, chi_true]
    ring
  have hant : (antipode x = (fun _ => false)) ↔ (x = (fun _ => true)) := by
    constructor
    · intro h
      funext i
      have hi := congrFun h i
      simp only [antipode, Bool.not_eq_false'] at hi
      exact hi
    · intro h
      subst h
      funext i
      simp [antipode]
  have hpow : (2 : ℤ) ^ d = 2 * (2 : ℤ) ^ (d - 1) := by
    have : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
    conv_lhs => rw [this]
    rw [pow_succ']
  rw [sum_chi_eq, sum_chi_eq] at h2
  simp only [hant] at h2
  have h3 : (2 : ℤ) * (∑ S ∈ univ.filter (fun S : Fin d → Bool => Even (wt S)), chi S x) =
      2 * ((2 : ℤ) ^ (d - 1) *
        ((if x = (fun _ => false) then (1 : ℤ) else 0) +
         (if x = (fun _ => true) then (1 : ℤ) else 0))) := by
    rw [h1, h2, hpow]
    split_ifs <;> ring
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h3

/-- Linearity of `toggle` over finite sums of scalar multiples. -/
theorem toggle_sum {d : ℕ} {ι : Type*} (s : Fin d → Bool) (A : Finset ι)
    (c : ι → ℤ) (g : ι → (Fin d → Bool) → ℤ) (x : Fin d → Bool) :
    toggle s (fun y => ∑ k ∈ A, c k * g k y) x = ∑ k ∈ A, c k * toggle s (g k) x := by
  unfold toggle
  calc ∑ i, eps s i * ∑ k ∈ A, c k * g k (flip i x)
      = ∑ i, ∑ k ∈ A, c k * (eps s i * g k (flip i x)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
    _ = ∑ k ∈ A, ∑ i, c k * (eps s i * g k (flip i x)) := Finset.sum_comm
    _ = ∑ k ∈ A, c k * ∑ i, eps s i * g k (flip i x) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [← Finset.mul_sum]

/-- Walsh synthesis: when `oddLcm d ∣ m`, there is an antipodally invariant integral function `g`
with `T g = 2^{d-1} · antiIndicator m`. -/
theorem walsh_synthesis {d : ℕ} (hd : Odd d) (s : Fin d → Bool) (m : ℤ)
    (hdiv : oddLcm d ∣ m) :
    ∃ g : (Fin d → Bool) → ℤ, (∀ x, g (antipode x) = g x) ∧
      ∀ x, toggle s g x = (2 : ℤ) ^ (d - 1) * antiIndicator m x := by
  let A : Finset (Fin d → Bool) := univ.filter (fun S => Even (wt S))
  refine ⟨fun x => ∑ S ∈ A, (m / lam s S) * chi S x, ?_, ?_⟩
  · intro x
    apply Finset.sum_congr rfl
    intro S hS
    rw [chi_antipode S (Finset.mem_filter.mp hS).2 x]
  · intro x
    rw [toggle_sum]
    have hterm : ∀ S ∈ A, (m / lam s S) * toggle s (chi S) x = m * chi S x := by
      intro S _
      rw [toggle_chi]
      have hdvd : lam s S ∣ m := dvd_trans (lam_dvd_oddLcm hd s S) hdiv
      have hmul : (m / lam s S) * lam s S = m := Int.ediv_mul_cancel hdvd
      calc (m / lam s S) * (lam s S * chi S x)
          = ((m / lam s S) * lam s S) * chi S x := by ring
        _ = m * chi S x := by rw [hmul]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_even_chi_eq hd.pos]
    unfold antiIndicator
    split_ifs <;> ring

/-- Off-diagonal sum of a symmetric matrix over `Fin d` is even. -/
theorem even_offdiag_sum {d : ℕ} (a : Fin d → Fin d → ℤ) (hsym : ∀ i j, a i j = a j i) :
    (2 : ℤ) ∣ ∑ i : Fin d, ∑ j ∈ univ.erase i, a i j := by
  have hsplit : ∀ i : Fin d,
      (∑ j ∈ univ.erase i, a i j) =
        (∑ j ∈ univ.filter (fun j => i < j), a i j) +
        (∑ j ∈ univ.filter (fun j => j < i), a i j) := by
    intro i
    have hunion : univ.erase i =
        (univ.filter (fun j => i < j)) ∪ (univ.filter (fun j => j < i)) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      constructor
      · intro hne
        exact (lt_or_gt_of_ne hne).symm
      · rintro (h | h)
        · exact ne_of_gt h
        · exact ne_of_lt h
    have hdisj : Disjoint (univ.filter (fun j => i < j)) (univ.filter (fun j => j < i)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      exact lt_asymm hj1 hj2
    rw [hunion, Finset.sum_union hdisj]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  have hswap : (∑ i : Fin d, ∑ j ∈ univ.filter (fun j => j < i), a i j) =
      (∑ i : Fin d, ∑ j ∈ univ.filter (fun j => i < j), a i j) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    rw [hsym i j]
  rw [hswap, ← two_mul]
  exact dvd_mul_right 2 _

/-- For odd `d`, `T² f ≡ f (mod 2)` pointwise. -/
theorem toggle_sq_mod_two {d : ℕ} (hd : Odd d) (s : Fin d → Bool)
    (f : (Fin d → Bool) → ℤ) (x : Fin d → Bool) :
    (2 : ℤ) ∣ toggle s (toggle s f) x - f x := by
  let a : Fin d → Fin d → ℤ := fun i j => eps s i * eps s j * f (flip j (flip i x))
  have hsym : ∀ i j, a i j = a j i := by
    intro i j
    dsimp [a]
    rw [flip_comm, mul_comm (eps s i) (eps s j)]
  have hexp : toggle s (toggle s f) x = ∑ i : Fin d, ∑ j : Fin d, a i j := by
    unfold toggle
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [a]
    ring
  have hdiag : ∀ i : Fin d, a i i = f x := by
    intro i
    dsimp [a]
    rw [eps_sq, one_mul, flip_flip]
  have hdecomp : (∑ i : Fin d, ∑ j : Fin d, a i j) =
      (d : ℤ) * f x + ∑ i : Fin d, ∑ j ∈ univ.erase i, a i j := by
    have step : ∀ i : Fin d, (∑ j : Fin d, a i j) = f x + ∑ j ∈ univ.erase i, a i j := by
      intro i
      rw [← Finset.add_sum_erase univ (a i) (mem_univ i), hdiag i]
    simp_rw [step]
    rw [Finset.sum_add_distrib]
    simp
  rw [hexp, hdecomp]
  have hodd : (2 : ℤ) ∣ ((d : ℤ) - 1) * f x := by
    obtain ⟨k, hk⟩ := hd
    refine ⟨(k : ℤ) * f x, ?_⟩
    push_cast [hk]
    ring
  have hoff := even_offdiag_sum a hsym
  have hrew : (d : ℤ) * f x + (∑ i : Fin d, ∑ j ∈ univ.erase i, a i j) - f x =
      ((d : ℤ) - 1) * f x + ∑ i : Fin d, ∑ j ∈ univ.erase i, a i j := by ring
  rw [hrew]
  exact dvd_add hodd hoff

/-- One 2-adic descent step: if `T f = 2 u` and `d` is odd, then `f / 2` is an integral
preimage of `u` preserving antipodal invariance. -/
theorem descend_step {d : ℕ} (hd : Odd d) (s : Fin d → Bool)
    (f u : (Fin d → Bool) → ℤ) (hant : ∀ x, f (antipode x) = f x)
    (hTf : ∀ x, toggle s f x = 2 * u x) :
    ∃ f' : (Fin d → Bool) → ℤ, (∀ x, f' (antipode x) = f' x) ∧
      ∀ x, toggle s f' x = u x := by
  have heven : ∀ x, (2 : ℤ) ∣ f x := by
    intro x
    have hT2 : (2 : ℤ) ∣ toggle s (toggle s f) x := by
      show (2 : ℤ) ∣ ∑ i, eps s i * toggle s f (flip i x)
      apply Finset.dvd_sum
      intro i _
      have hi : toggle s f (flip i x) = 2 * u (flip i x) := hTf (flip i x)
      rw [hi]
      exact ⟨eps s i * u (flip i x), by ring⟩
    have hmod := toggle_sq_mod_two hd s f x
    have hsub := dvd_sub hT2 hmod
    simpa using hsub
  refine ⟨fun x => f x / 2, ?_, ?_⟩
  · intro x
    dsimp only
    rw [hant x]
  · intro x
    have h2f : ∀ y, 2 * (f y / 2) = f y := fun y => Int.mul_ediv_cancel' (heven y)
    have hmul : 2 * toggle s (fun y => f y / 2) x = toggle s f x := by
      unfold toggle
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      calc 2 * (eps s i * (f (flip i x) / 2))
          = eps s i * (2 * (f (flip i x) / 2)) := by ring
        _ = eps s i * f (flip i x) := by rw [h2f]
    have heq : 2 * toggle s (fun y => f y / 2) x = 2 * u x := by
      rw [hmul, hTf x]
    exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) heq

/-- Iterated 2-adic descent: cancel any power `2^k` on the right-hand side for odd `d`. -/
theorem descend_pow_two {d : ℕ} (hd : Odd d) (s : Fin d → Bool) (u : (Fin d → Bool) → ℤ) :
    ∀ k : ℕ, (∃ g : (Fin d → Bool) → ℤ, (∀ x, g (antipode x) = g x) ∧
      ∀ x, toggle s g x = (2 : ℤ) ^ k * u x) →
    ∃ f : (Fin d → Bool) → ℤ, (∀ x, f (antipode x) = f x) ∧ ∀ x, toggle s f x = u x := by
  intro k
  induction k with
  | zero =>
    rintro ⟨g, hant, hg⟩
    refine ⟨g, hant, fun x => ?_⟩
    simpa using hg x
  | succ k ih =>
    rintro ⟨g, hant, hg⟩
    have hg' : ∀ x, toggle s g x = 2 * ((2 : ℤ) ^ k * u x) := by
      intro x
      rw [hg x, pow_succ']
      ring
    obtain ⟨g', hant', hg''⟩ := descend_step hd s g (fun x => (2 : ℤ) ^ k * u x) hant hg'
    exact ih ⟨g', hant', hg''⟩

/-- **Sufficiency** ("if") for hub row `a1c29151ab17`. -/
theorem sufficiency {d : ℕ} (hd : Odd d) (s : Fin d → Bool) (m : ℤ)
    (hdiv : oddLcm d ∣ m) :
    ∃ f : (Fin d → Bool) → ℤ, (∀ x, f (antipode x) = f x) ∧
      ∀ x, toggle s f x = antiIndicator m x := by
  exact descend_pow_two hd s (antiIndicator m) (d - 1) (walsh_synthesis hd s m hdiv)

/-- Exact statement of pnp hub row `a1c29151ab17` (180p t2 L3). -/
theorem hub_a1c29151ab17 :
    ∀ (d : ℕ), Odd d → ∀ (s : Fin d → Bool) (m : ℤ),
      ((∃ f : (Fin d → Bool) → ℤ,
        (∀ x, f (fun i => !(x i)) = f x) ∧
        ∀ x, (∑ i, (if s i then (-1 : ℤ) else 1) *
          f (fun j => if j = i then !(x j) else x j)) =
          (if x = (fun _ => false) then m else 0) +
          (if x = (fun _ => true) then m else 0)) ↔
        ((Finset.range (d + 1)).filter (fun j => j % 2 = 1)).lcm (fun j => (j : ℤ)) ∣ m) := by
  intro d hd s m
  exact ⟨necessity hd s m, sufficiency hd s m⟩

/-- Break test 1: for even `d = 2`, `T² δ_0 ≡ 0 ≢ δ_0 (mod 2)` at `0`, so odd `d` is
necessary for `toggle_sq_mod_two`. -/
theorem break_even_d_sq_mod_two :
    ¬ ((2 : ℤ) ∣ toggle (fun _ : Fin 2 => false)
        (toggle (fun _ : Fin 2 => false) (fun x => if x = (fun _ => false) then 1 else 0))
        (fun _ => false) - 1) := by
  decide

/-- Break test 2: for `d = 3` and `m = 1`, `oddLcm 3 = 3 ∤ 1`, so no antipodally invariant
preimage exists. -/
theorem break_non_divisible_m :
    ¬ (∃ f : (Fin 3 → Bool) → ℤ, (∀ x, f (antipode x) = f x) ∧
      ∀ x, toggle (fun _ => false) f x = antiIndicator 1 x) := by
  intro h
  have hdvd : oddLcm 3 ∣ (1 : ℤ) := necessity ⟨1, rfl⟩ (fun _ => false) 1 h
  have h3 : oddLcm 3 = 3 := by decide
  rw [h3] at hdvd
  omega

end KBL.SignedToggleWalshComplete
