import Mathlib

/-!
# GF(4) MRRW1 linear-code bound `64 * M ≤ 25 * R` (Navon–Samorodnitsky spectral proof)

Proves pnp certified-cut row `d74cdd8125b9` (piece 3 of 4 of `084c9c130138`, L2 t2 r1 30p,
defs `none`): over any finite field `F` of cardinality 4, there exists `M0 : ℕ` such that
every GF(4)-linear `[R, M, ≥ M]` code with `M0 ≤ M` satisfies `64 * M ≤ 25 * R`.

The proof is completely elementary over `ℚ` (no `Real.log`, `Real.exp`, `Real.sqrt`,
`ℂ`, Krawtchouk polynomials, or Delsarte LP):
1. Characteristic 2 (`1 + 1 = 0`) and Frobenius trace `a + a ^ 2 ∈ {0, 1}` give a canonical
   basis-free `±1`-valued additive character `χ : F → ℚ` (`a + a^2 = 0 ↦ 1, else -1`) with
   Walsh–Hadamard orthogonality on `Fin R → F`.
2. Dual-code size `|C⊥| * 4^M = 4^R` and indicator orthogonality for `range enc` via pure finite sums.
3. Parseval and Hamming-graph adjacency eigenvalue identity
   `∑ y, (3 * R - 4 * wt y) * (fhat y)^2 = 4^R * ∑ x, f x * (A_H f) x`.
4. Explicit rational parabolic-tent radial test function
   `g(w) = (1129/5000)^w * (r + 1 - w) * (w + 3001 - r)`
   supported on `[r - 3000, r]` with `r = 13 * R / 98`, giving pointwise
   `(A_H f) x ≥ (23/16 + 1/5000) * R * f x` for all `R ≥ 20_000_000`.
5. Pure-rational Chernoff ball-volume bound with `t = 13/255` and
   `98^98 * 3^13 < 4^38 * 13^13 * 85^85` (`38/98 = 19/49 < 25/64` since `1216 < 1225`).

Created with AI assistance.
-/

namespace GF4MRRW1

section Char

lemma one_add_one_eq_zero {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 4) : (1 : F) + 1 = 0 := by
  have h : (-1 : F) ^ 4 = (-1 : F) := by
    have := FiniteField.pow_card (-1 : F); rwa [hF] at this
  have h1 : (-1 : F) ^ 4 = 1 := by ring
  have h2 : (1 : F) = -1 := h1.symm.trans h
  calc (1 : F) + 1 = 1 + (-1) := by nth_rw 2 [h2]
    _ = 0 := add_neg_cancel 1

lemma add_self_eq_zero {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 4) (a : F) : a + a = 0 := by
  have h : a + a = a * ((1 : F) + 1) := by ring
  rw [h, one_add_one_eq_zero hF, mul_zero]

lemma pow_four_eq_self {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 4) (a : F) : a ^ 4 = a := by
  have h := FiniteField.pow_card a
  rwa [hF] at h

lemma trace_eq_zero_or_one {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 4) (a : F) : a + a ^ 2 = 0 ∨ a + a ^ 2 = 1 := by
  have hmul : (a + a ^ 2) * (a + a ^ 2 + 1) = 0 := by
    have h1 : (a + a ^ 2) * (a + a ^ 2 + 1) =
        (a ^ 4 + a) + ((a ^ 2 + a ^ 2) + (a ^ 3 + a ^ 3)) := by ring
    rw [h1, pow_four_eq_self hF, add_self_eq_zero hF, add_self_eq_zero hF,
      add_self_eq_zero hF, add_zero, add_zero]
  rcases mul_eq_zero.mp hmul with h0 | h1
  · exact Or.inl h0
  · right
    calc a + a ^ 2 = (a + a ^ 2 + 1) + 1 := by
          rw [add_assoc, one_add_one_eq_zero hF, add_zero]
      _ = 0 + 1 := by rw [h1]
      _ = 1 := zero_add 1

lemma trace_add {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 4) (a b : F) :
    (a + b) + (a + b) ^ 2 = (a + a ^ 2) + (b + b ^ 2) := by
  have h1 : (a + b) + (a + b) ^ 2 = (a + a ^ 2) + (b + b ^ 2) + (a * b + a * b) := by ring
  rw [h1, add_self_eq_zero hF, add_zero]

def chi {F : Type} [Field F] [DecidableEq F] (a : F) : ℚ :=
  if a + a ^ 2 = 0 then 1 else -1

lemma chi_zero {F : Type} [Field F] [DecidableEq F] : chi (0 : F) = 1 := by
  simp [chi]

lemma chi_add {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 4) (a b : F) : chi (a + b) = chi a * chi b := by
  unfold chi
  rw [trace_add hF]
  rcases trace_eq_zero_or_one hF a with ha | ha <;>
  rcases trace_eq_zero_or_one hF b with hb | hb <;>
  simp [ha, hb, one_add_one_eq_zero hF]

lemma chi_sum {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 4) {ι : Type*} (s : Finset ι) (f : ι → F) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add hF, ih]

lemma exists_trace_ne_zero {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 4) : ∃ c : F, c + c ^ 2 ≠ 0 := by
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset F) ⊆ {(0 : F), 1} := by
    intro x _
    have hx := h x
    have hmul : x * (x + 1) = 0 := by
      calc x * (x + 1) = x + x ^ 2 := by ring
        _ = 0 := hx
    rcases mul_eq_zero.mp hmul with hx0 | hx1
    · simp [hx0]
    · have : x = 1 := by
        calc x = (x + 1) + 1 := by rw [add_assoc, one_add_one_eq_zero hF, add_zero]
          _ = 0 + 1 := by rw [hx1]
          _ = 1 := zero_add 1
      simp [this]
  have hle : (Finset.univ : Finset F).card ≤ ({(0 : F), 1} : Finset F).card :=
    Finset.card_le_card hsub
  rw [Finset.card_univ, hF, Finset.card_pair zero_ne_one] at hle
  omega

lemma sum_chi_univ {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 4) : ∑ c : F, chi c = 0 := by
  rcases exists_trace_ne_zero hF with ⟨c0, hc0⟩
  have hchi0 : chi c0 = -1 := by simp [chi, hc0]
  have hshift : ∑ c : F, chi c = ∑ c : F, chi (c + c0) :=
    (Fintype.sum_equiv (Equiv.addRight c0) _ _ (fun _ => rfl)).symm
  have hmul : ∑ c : F, chi (c + c0) = chi c0 * ∑ c : F, chi c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [chi_add hF, mul_comm]
  rw [hmul, hchi0] at hshift
  linarith

lemma sum_chi_mul {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 4) (a : F) :
    ∑ b : F, chi (a * b) = if a = 0 then 4 else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [chi_zero, hF]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h ha)]
    have heq : ∑ b : F, chi (a * b) = ∑ c : F, chi c :=
      Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ (fun _ => rfl)
    rw [heq, sum_chi_univ hF]

lemma sum_chi_mul_ne_zero {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 4) (a : F) :
    ∑ c ∈ Finset.univ.filter (fun x : F => x ≠ 0), chi (c * a) = if a = 0 then 3 else -1 := by
  have hsplit : ∑ c : F, chi (c * a) =
      chi (0 * a) + ∑ c ∈ Finset.univ.filter (fun x : F => x ≠ 0), chi (c * a) := by
    have hfilt : Finset.univ.filter (fun x : F => x ≠ 0) = (Finset.univ : Finset F).erase 0 := by
      ext x; simp
    rw [hfilt]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))).symm
  have hcomm : ∑ c : F, chi (c * a) = ∑ c : F, chi (a * c) :=
    Finset.sum_congr rfl fun c _ => by rw [mul_comm]
  rw [hcomm, sum_chi_mul hF, zero_mul, chi_zero] at hsplit
  by_cases ha : a = 0
  · simp [ha] at hsplit ⊢; linarith
  · simp [ha] at hsplit ⊢; linarith

def dot {F : Type} [Field F] {n : ℕ} (x y : Fin n → F) : F := ∑ i : Fin n, x i * y i

lemma dot_comm {F : Type} [Field F] {n : ℕ} (x y : Fin n → F) : dot x y = dot y x := by
  unfold dot; refine Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma dot_add_left {F : Type} [Field F] {n : ℕ} (x y z : Fin n → F) :
    dot (x + y) z = dot x z + dot y z := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dot_add_right {F : Type} [Field F] {n : ℕ} (x y z : Fin n → F) :
    dot x (y + z) = dot x y + dot x z := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma sum_chi_dot {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 4) {n : ℕ} (a : Fin n → F) :
    ∑ x : Fin n → F, chi (dot a x) = if a = 0 then (4 : ℚ) ^ n else 0 := by
  have h1 : ∀ x : Fin n → F, chi (dot a x) = ∏ i : Fin n, chi (a i * x i) := fun x =>
    chi_sum hF Finset.univ (fun i => a i * x i)
  simp_rw [h1]
  have h2 : (∏ i : Fin n, ∑ b : F, chi (a i * b)) =
      ∑ x : Fin n → F, ∏ i : Fin n, chi (a i * x i) :=
    Fintype.prod_sum (fun i b => chi (a i * b))
  rw [← h2]
  simp_rw [sum_chi_mul hF]
  by_cases ha : a = 0
  · subst ha
    simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h ha)]
    have hex : ∃ i : Fin n, a i ≠ 0 := by
      by_contra hall; push Not at hall; exact ha (funext hall)
    rcases hex with ⟨i0, hi0⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])

def wt {F : Type} [Field F] [DecidableEq F] {n : ℕ} (x : Fin n → F) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => x i ≠ 0)).card

lemma sum_chi_adj_eigenvalue {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 4) {n : ℕ} (y : Fin n → F) :
    ∑ i : Fin n, ∑ c ∈ Finset.univ.filter (fun x : F => x ≠ 0), chi (c * y i) =
      3 * (n : ℚ) - 4 * (wt y : ℚ) := by
  simp_rw [sum_chi_mul_ne_zero hF]
  have hterm : ∀ i : Fin n,
      (if y i = 0 then (3 : ℚ) else -1) = 3 - 4 * (if y i ≠ 0 then (1 : ℚ) else 0) := by
    intro i; by_cases h : y i = 0 <;> simp [h]
    norm_num
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_boole]
  unfold wt
  ring

end Char

section Fourier

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def fhat {R : ℕ} (f : (Fin R → F) → ℚ) (y : Fin R → F) : ℚ :=
  ∑ x : Fin R → F, f x * chi (dot x y)

def adj {R : ℕ} (f : (Fin R → F) → ℚ) (x : Fin R → F) : ℚ :=
  ∑ l : Fin R, ∑ c ∈ Finset.univ.filter (fun a : F => a ≠ 0), f (Function.update x l (x l + c))

lemma parseval (hF : Fintype.card F = 4) {R : ℕ} (f : (Fin R → F) → ℚ) :
    ∑ y : Fin R → F, (fhat f y) ^ 2 = (4 : ℚ) ^ R * ∑ x : Fin R → F, (f x) ^ 2 := by
  have hsq : ∀ y : Fin R → F, (fhat f y) ^ 2 =
      ∑ x : Fin R → F, ∑ z : Fin R → F, f x * f z * chi (dot (x + z) y) := by
    intro y
    rw [sq, fhat, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [dot_add_left, chi_add hF]
    ring
  simp_rw [hsq]
  rw [Finset.sum_comm]
  trans ∑ x : Fin R → F, ∑ z : Fin R → F, f x * f z * ∑ y : Fin R → F, chi (dot (x + z) y)
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.mul_sum]
  · simp_rw [sum_chi_dot hF]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hzx : ∀ z : Fin R → F, x + z = 0 ↔ z = x := by
      intro z
      constructor
      · intro h
        funext i
        have hi := congrFun h i
        dsimp at hi
        calc z i = 0 + z i := (zero_add _).symm
          _ = (x i + x i) + z i := by rw [add_self_eq_zero hF]
          _ = x i + (x i + z i) := add_assoc _ _ _
          _ = x i + 0 := by rw [hi]
          _ = x i := add_zero _
      · intro h
        rw [h]
        funext i
        exact add_self_eq_zero hF (x i)
    simp_rw [hzx, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring

lemma adj_fourier (hF : Fintype.card F = 4) {R : ℕ} (f : (Fin R → F) → ℚ) :
    ∑ y : Fin R → F, (3 * (R : ℚ) - 4 * (wt y : ℚ)) * (fhat f y) ^ 2 =
      (4 : ℚ) ^ R * ∑ x : Fin R → F, f x * adj f x := by
  let nz : Finset F := Finset.univ.filter (fun a : F => a ≠ 0)
  have h1 : ∀ y : Fin R → F,
      (3 * (R : ℚ) - 4 * (wt y : ℚ)) * (fhat f y) ^ 2 =
      ∑ l : Fin R, ∑ c ∈ nz, ∑ x : Fin R → F, ∑ z : Fin R → F,
        f x * f z * chi (dot (x + z + Pi.single l c) y) := by
    intro y
    rw [← sum_chi_adj_eigenvalue hF y, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [sq, fhat, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hdot : dot (x + z + Pi.single l c) y = dot x y + dot z y + c * y l := by
      rw [dot_add_left, dot_add_left]
      congr 1
      unfold dot
      have hterm : ∀ i : Fin R,
          (Pi.single l c : Fin R → F) i * y i = if i = l then c * y l else 0 := by
        intro i
        by_cases hil : i = l
        · subst hil; simp
        · simp [hil]
      simp_rw [hterm]
      simp
    rw [hdot, chi_add hF, chi_add hF]
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  trans ∑ l : Fin R, ∑ c ∈ nz, ∑ x : Fin R → F, ∑ z : Fin R → F,
      f x * f z * ∑ y : Fin R → F, chi (dot (x + z + Pi.single l c) y)
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.mul_sum]
  · simp_rw [sum_chi_dot hF]
    have hzx : ∀ (l : Fin R) (c : F) (x z : Fin R → F),
        x + z + Pi.single l c = 0 ↔ z = Function.update x l (x l + c) := by
      intro l c x z
      constructor
      · intro h
        funext i
        have hi := congrFun h i
        dsimp at hi
        by_cases hil : i = l
        · subst hil
          simp only [Function.update_self, Pi.single_eq_same] at hi ⊢
          calc z i = 0 + z i := (zero_add _).symm
            _ = ((x i + c) + (x i + c)) + z i := by rw [add_self_eq_zero hF]
            _ = (x i + c) + (x i + z i + c) := by ring
            _ = (x i + c) + 0 := by rw [hi]
            _ = x i + c := add_zero _
        · simp only [Function.update_of_ne hil, Pi.single_eq_of_ne hil, add_zero] at hi ⊢
          calc z i = 0 + z i := (zero_add _).symm
            _ = (x i + x i) + z i := by rw [add_self_eq_zero hF]
            _ = x i + (x i + z i) := add_assoc _ _ _
            _ = x i + 0 := by rw [hi]
            _ = x i := add_zero _
      · intro h
        rw [h]
        funext i
        dsimp
        by_cases hil : i = l
        · subst hil
          simp only [Function.update_self, Pi.single_eq_same]
          calc x i + (x i + c) + c = (x i + x i) + (c + c) := by ring
            _ = 0 + 0 := by rw [add_self_eq_zero hF, add_self_eq_zero hF]
            _ = 0 := add_zero 0
        · simp only [Function.update_of_ne hil, Pi.single_eq_of_ne hil, add_zero]
          exact add_self_eq_zero hF (x i)
    simp_rw [hzx]
    have hstep : ∀ (l : Fin R) (c : F),
        (∑ x : Fin R → F, ∑ z : Fin R → F,
          f x * f z * if z = Function.update x l (x l + c) then (4 : ℚ) ^ R else 0) =
        (4 : ℚ) ^ R * ∑ x : Fin R → F, f x * f (Function.update x l (x l + c)) := by
      intro l c
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [mul_comm, mul_left_comm]
    simp_rw [hstep, ← Finset.mul_sum]
    congr 1
    calc ∑ l : Fin R, ∑ c ∈ nz, ∑ x : Fin R → F, f x * f (Function.update x l (x l + c))
        = ∑ l : Fin R, ∑ x : Fin R → F, ∑ c ∈ nz, f x * f (Function.update x l (x l + c)) := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = ∑ x : Fin R → F, ∑ l : Fin R, ∑ c ∈ nz, f x * f (Function.update x l (x l + c)) :=
          Finset.sum_comm
      _ = ∑ x : Fin R → F, f x * adj f x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [adj, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]

end Fourier

section CodeDuality

def enc {F : Type} [Field F] {R M : ℕ} (A : Fin R → Fin M → F) (x : Fin M → F) : Fin R → F :=
  fun l => ∑ i : Fin M, A l i * x i

def dualSet {F : Type} [Field F] [Fintype F] [DecidableEq F] {R M : ℕ}
    (A : Fin R → Fin M → F) : Finset (Fin R → F) :=
  Finset.univ.filter (fun u => ∀ i : Fin M, ∑ l : Fin R, A l i * u l = 0)

lemma dot_enc {F : Type} [Field F] {R M : ℕ} (A : Fin R → Fin M → F)
    (u : Fin R → F) (x : Fin M → F) :
    dot u (enc A x) = ∑ i : Fin M, (∑ l : Fin R, A l i * u l) * x i := by
  simp only [dot, enc, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma dualSet_card {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 4) {R M : ℕ} (A : Fin R → Fin M → F)
    (hinj : ∀ x : Fin M → F, enc A x = 0 → x = 0) :
    ((dualSet A).card : ℚ) * (4 : ℚ) ^ M = (4 : ℚ) ^ R := by
  have h1 : ∑ u : Fin R → F, ∑ x : Fin M → F, chi (dot u (enc A x)) = (4 : ℚ) ^ R := by
    rw [Finset.sum_comm]
    have hinner : ∀ x : Fin M → F,
        ∑ u : Fin R → F, chi (dot u (enc A x)) = if enc A x = 0 then (4 : ℚ) ^ R else 0 := by
      intro x
      simp_rw [dot_comm _ (enc A x)]
      exact sum_chi_dot hF (enc A x)
    simp_rw [hinner]
    have hiff : ∀ x : Fin M → F, enc A x = 0 ↔ x = 0 := fun x =>
      ⟨hinj x, fun hx => by subst hx; funext l; simp [enc]⟩
    simp_rw [hiff]
    simp
  have h2 : ∑ u : Fin R → F, ∑ x : Fin M → F, chi (dot u (enc A x)) =
      ((dualSet A).card : ℚ) * (4 : ℚ) ^ M := by
    have hinner : ∀ u : Fin R → F,
        ∑ x : Fin M → F, chi (dot u (enc A x)) =
          if u ∈ dualSet A then (4 : ℚ) ^ M else 0 := by
      intro u
      simp_rw [dot_enc]
      have hdot := sum_chi_dot hF (fun i : Fin M => ∑ l : Fin R, A l i * u l)
      simpa [dot, dualSet, funext_iff] using hdot
    simp_rw [hinner]
    simp
  linarith

lemma dualSet_zero_mem {F : Type} [Field F] [Fintype F] [DecidableEq F] {R M : ℕ}
    (A : Fin R → Fin M → F) : (0 : Fin R → F) ∈ dualSet A := by
  simp [dualSet]

lemma sum_dual_chi_eq_zero_of_not_in_range {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 4) {R M : ℕ}
    (A : Fin R → Fin M → F) (hinj : ∀ x : Fin M → F, enc A x = 0 → x = 0)
    (y : Fin R → F) (hy : ∀ x : Fin M → F, enc A x ≠ y) :
    ∑ u ∈ dualSet A, chi (dot u y) = 0 := by
  have htotal : ∑ z : Fin R → F, (∑ u ∈ dualSet A, chi (dot u z)) ^ 2 =
      (4 : ℚ) ^ R * ((dualSet A).card : ℚ) := by
    have hsq : ∀ z : Fin R → F, (∑ u ∈ dualSet A, chi (dot u z)) ^ 2 =
        ∑ u ∈ dualSet A, ∑ v ∈ dualSet A, chi (dot (u + v) z) := by
      intro z
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [dot_add_left, chi_add hF]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    trans ∑ u ∈ dualSet A, ∑ v ∈ dualSet A, ∑ z : Fin R → F, chi (dot (u + v) z)
    · refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
    · simp_rw [sum_chi_dot hF]
      have huv : ∀ u v : Fin R → F, u + v = 0 ↔ v = u := by
        intro u v
        constructor
        · intro h
          funext i
          have hi := congrFun h i
          dsimp at hi
          calc v i = 0 + v i := (zero_add _).symm
            _ = (u i + u i) + v i := by rw [add_self_eq_zero hF]
            _ = u i + (u i + v i) := add_assoc _ _ _
            _ = u i + 0 := by rw [hi]
            _ = u i := add_zero _
        · intro h
          rw [h]
          funext i
          exact add_self_eq_zero hF (u i)
      simp_rw [huv]
      have hrow : ∀ u ∈ dualSet A,
          (∑ v ∈ dualSet A, if v = u then (4 : ℚ) ^ R else 0) = (4 : ℚ) ^ R := by
        intro u hu
        rw [Finset.sum_ite_eq' (dualSet A) u, ite_eq_left_iff.mpr (fun h => absurd hu h)]
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, mul_comm]
  let codeSet : Finset (Fin R → F) := Finset.univ.image (enc A)
  have hcode_card : (codeSet.card : ℚ) = (4 : ℚ) ^ M := by
    have hinj' : Function.Injective (enc A) := by
      intro x₁ x₂ h
      have hdiff : enc A (x₁ + x₂) = 0 := by
        funext l
        simp only [enc, Pi.add_apply, mul_add, Finset.sum_add_distrib, Pi.zero_apply]
        have hl := congrFun h l
        simp only [enc] at hl
        rw [hl, add_self_eq_zero hF]
      have hx := hinj _ hdiff
      funext i
      have hi := congrFun hx i
      dsimp at hi
      calc x₁ i = x₁ i + 0 := (add_zero _).symm
        _ = x₁ i + (x₂ i + x₂ i) := by rw [add_self_eq_zero hF]
        _ = (x₁ i + x₂ i) + x₂ i := (add_assoc _ _ _).symm
        _ = 0 + x₂ i := by rw [hi]
        _ = x₂ i := zero_add _
    rw [Finset.card_image_of_injective _ hinj', Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, hF]
    push_cast
    rfl
  have hcode_sum : ∑ z ∈ codeSet, (∑ u ∈ dualSet A, chi (dot u z)) ^ 2 =
      (4 : ℚ) ^ R * ((dualSet A).card : ℚ) := by
    have hval : ∀ z ∈ codeSet, (∑ u ∈ dualSet A, chi (dot u z)) ^ 2 = ((dualSet A).card : ℚ) ^ 2 := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
      have h1 : ∀ u ∈ dualSet A, chi (dot u (enc A x)) = 1 := by
        intro u hu
        rw [dot_enc]
        have hu' : ∀ i : Fin M, ∑ l : Fin R, A l i * u l = 0 := (Finset.mem_filter.mp hu).2
        simp [hu', chi_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, hcode_card]
    have hdc := dualSet_card hF A hinj
    nlinarith
  have hrest : ∑ z ∈ (Finset.univ : Finset (Fin R → F)) \ codeSet,
      (∑ u ∈ dualSet A, chi (dot u z)) ^ 2 = 0 := by
    have hsplit : ∑ z ∈ codeSet, (∑ u ∈ dualSet A, chi (dot u z)) ^ 2 +
        ∑ z ∈ (Finset.univ : Finset (Fin R → F)) \ codeSet,
          (∑ u ∈ dualSet A, chi (dot u z)) ^ 2 =
        ∑ z : Fin R → F, (∑ u ∈ dualSet A, chi (dot u z)) ^ 2 :=
      by rw [add_comm]; exact Finset.sum_sdiff (Finset.subset_univ codeSet)
    linarith
  have hy_mem : y ∈ (Finset.univ : Finset (Fin R → F)) \ codeSet := by
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ y, ?_⟩
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
    exact hy x hx
  have hsq0 : (∑ u ∈ dualSet A, chi (dot u y)) ^ 2 = 0 := by
    have hle : (∑ u ∈ dualSet A, chi (dot u y)) ^ 2 ≤
        ∑ z ∈ (Finset.univ : Finset (Fin R → F)) \ codeSet,
          (∑ u ∈ dualSet A, chi (dot u z)) ^ 2 :=
      Finset.single_le_sum (f := fun z => (∑ u ∈ dualSet A, chi (dot u z)) ^ 2) (fun _ _ => sq_nonneg _) hy_mem
    linarith [sq_nonneg (∑ u ∈ dualSet A, chi (dot u y))]
  exact sq_eq_zero_iff.mp hsq0

end CodeDuality

section TestFunction

def alpha_q : ℚ := 1129 / 5000

def tentG (R : ℕ) (w : ℕ) : ℚ :=
  if (13 * R) / 98 - 3000 ≤ w ∧ w ≤ (13 * R) / 98 then
    alpha_q ^ w * (((13 * R) / 98 + 1 - w : ℕ) : ℚ) * ((w + 3001 - (13 * R) / 98 : ℕ) : ℚ)
  else 0

lemma tentG_nonneg (R w : ℕ) : 0 ≤ tentG R w := by
  unfold tentG
  split_ifs
  · unfold alpha_q; positivity
  · exact le_refl 0

lemma tentG_pos_at_r {R : ℕ} (hR : 20000000 ≤ R) : 0 < tentG R ((13 * R) / 98) := by
  unfold tentG
  rw [ite_eq_left_iff.mpr (fun h => absurd ⟨by omega, le_refl _⟩ h)]
  have h1 : (0 : ℚ) < alpha_q ^ ((13 * R) / 98) := by unfold alpha_q; positivity
  have h2 : (0 : ℚ) < (((13 * R) / 98 + 1 - (13 * R) / 98 : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 0 < (13 * R) / 98 + 1 - (13 * R) / 98)
  have h3 : (0 : ℚ) < (((13 * R) / 98 + 3001 - (13 * R) / 98 : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 0 < (13 * R) / 98 + 3001 - (13 * R) / 98)
  positivity

lemma tentG_eq_zero_of_gt {R w : ℕ} (hw : (13 * R) / 98 < w) : tentG R w = 0 := by
  unfold tentG
  rw [ite_eq_right_iff.mpr (fun h => by omega)]

lemma tentG_eigen_ineq {R w : ℕ} (hR : 20000000 ≤ R) (hwR : w ≤ R) :
    ((23 : ℚ) / 16 + 1 / 5000) * (R : ℚ) * tentG R w ≤
      (w : ℚ) * tentG R (w - 1) + 2 * (w : ℚ) * tentG R w +
      3 * ((R - w : ℕ) : ℚ) * tentG R (w + 1) := by
  set r := (13 * R) / 98 with hr_def
  have hr_ge : 2653061 ≤ r := by omega
  have hr_le : 98 * r ≤ 13 * R := by omega
  have hr_ge2 : 13 * R ≤ 98 * r + 97 := by omega
  by_cases hwin : r - 3000 ≤ w ∧ w ≤ r
  · rcases hwin with ⟨hw_lo, hw_hi⟩
    set u := r - w with hu_def
    have hu_le : u ≤ 3000 := by omega
    have hw_eq : w + u = r := by omega
    have hPw : ((r + 1 - w : ℕ) : ℚ) * ((w + 3001 - r : ℕ) : ℚ) =
        ((u : ℚ) + 1) * ((3001 : ℚ) - (u : ℚ)) := by
      have h1 : (r + 1 - w : ℕ) = u + 1 := by omega
      have h2 : (w + 3001 - r : ℕ) = 3001 - u := by omega
      rw [h1, h2]
      push_cast [show u ≤ 3001 by omega]
      ring
    have hgw : tentG R w = alpha_q ^ w * (((u : ℚ) + 1) * ((3001 : ℚ) - (u : ℚ))) := by
      unfold tentG
      rw [← hr_def, ite_eq_left_iff.mpr (fun h => absurd ⟨hw_lo, hw_hi⟩ h), mul_assoc, hPw]
    have hgm1 : tentG R (w - 1) =
        alpha_q ^ (w - 1) * (((u : ℚ) + 2) * ((3000 : ℚ) - (u : ℚ))) := by
      unfold tentG
      rw [← hr_def]
      by_cases huL : u = 3000
      · rw [ite_eq_right_iff.mpr (fun h => by omega)]
        rw [huL]
        push_cast
        ring
      · rw [ite_eq_left_iff.mpr (fun h => absurd (by omega) h)]
        have h1 : (r + 1 - (w - 1) : ℕ) = u + 2 := by omega
        have h2 : (w - 1 + 3001 - r : ℕ) = 3000 - u := by omega
        rw [mul_assoc, h1, h2]
        push_cast [hu_le]
        ring
    have hgp1 : tentG R (w + 1) =
        alpha_q ^ (w + 1) * ((u : ℚ) * ((3002 : ℚ) - (u : ℚ))) := by
      unfold tentG
      rw [← hr_def]
      by_cases hu0 : u = 0
      · rw [ite_eq_right_iff.mpr (fun h => by omega)]
        rw [hu0]
        push_cast
        ring
      · rw [ite_eq_left_iff.mpr (fun h => absurd (by omega) h)]
        have h1 : (r + 1 - (w + 1) : ℕ) = u := by omega
        have h2 : (w + 1 + 3001 - r : ℕ) = 3002 - u := by omega
        rw [mul_assoc, h1, h2]
        push_cast [show u ≤ 3002 by omega]
        ring
    rw [hgw, hgm1, hgp1]
    have hw_pos : 1 ≤ w := by omega
    have hpow_m1 : alpha_q ^ (w - 1) = alpha_q ^ w * alpha_q⁻¹ := by
      have hw1 : w = (w - 1) + 1 := by omega
      conv_rhs => rw [hw1, pow_succ]
      have ha : alpha_q ≠ 0 := by unfold alpha_q; norm_num
      field_simp [ha]
    have hpow_p1 : alpha_q ^ (w + 1) = alpha_q ^ w * alpha_q := by rw [pow_succ]
    rw [hpow_m1, hpow_p1]
    have hαpos : (0 : ℚ) < alpha_q ^ w := by unfold alpha_q; positivity
    suffices hsuff :
        ((23 : ℚ) / 16 + 1 / 5000) * (R : ℚ) * (((u : ℚ) + 1) * ((3001 : ℚ) - (u : ℚ))) ≤
        (w : ℚ) * alpha_q⁻¹ * (((u : ℚ) + 2) * ((3000 : ℚ) - (u : ℚ))) +
        2 * (w : ℚ) * (((u : ℚ) + 1) * ((3001 : ℚ) - (u : ℚ))) +
        3 * ((R - w : ℕ) : ℚ) * alpha_q * ((u : ℚ) * ((3002 : ℚ) - (u : ℚ))) by
      calc ((23 : ℚ) / 16 + 1 / 5000) * (R : ℚ) *
              (alpha_q ^ w * (((u : ℚ) + 1) * ((3001 : ℚ) - (u : ℚ))))
          = alpha_q ^ w * (((23 : ℚ) / 16 + 1 / 5000) * (R : ℚ) *
              (((u : ℚ) + 1) * ((3001 : ℚ) - (u : ℚ)))) := by ring
        _ ≤ alpha_q ^ w * ((w : ℚ) * alpha_q⁻¹ * (((u : ℚ) + 2) * ((3000 : ℚ) - (u : ℚ))) +
              2 * (w : ℚ) * (((u : ℚ) + 1) * ((3001 : ℚ) - (u : ℚ))) +
              3 * ((R - w : ℕ) : ℚ) * alpha_q * ((u : ℚ) * ((3002 : ℚ) - (u : ℚ)))) :=
            mul_le_mul_of_nonneg_left hsuff hαpos.le
        _ = (w : ℚ) * (alpha_q ^ w * alpha_q⁻¹ * (((u : ℚ) + 2) * ((3000 : ℚ) - (u : ℚ)))) +
              2 * (w : ℚ) * (alpha_q ^ w * (((u : ℚ) + 1) * ((3001 : ℚ) - (u : ℚ)))) +
              3 * ((R - w : ℕ) : ℚ) * (alpha_q ^ w * alpha_q * ((u : ℚ) * ((3002 : ℚ) - (u : ℚ)))) := by ring
    rw [Nat.cast_sub hwR]
    set P : ℚ := ((u : ℚ) + 1) * ((3001 : ℚ) - (u : ℚ))
    set D : ℚ := (2999 : ℚ) - 2 * (u : ℚ)
    have hu_q_nn : (0 : ℚ) ≤ (u : ℚ) := Nat.cast_nonneg u
    have hu_q_le : (u : ℚ) ≤ 3000 := by exact_mod_cast hu_le
    have hP_ge : (3001 : ℚ) ≤ P := by
      have h1 : (0 : ℚ) ≤ (u : ℚ) * (3000 - (u : ℚ)) := mul_nonneg hu_q_nn (by linarith)
      have h2 : P = 3001 + (u : ℚ) * (3000 - (u : ℚ)) := by dsimp [P]; ring
      linarith
    have hD_le_P : D ≤ P := by
      have h3 : (0 : ℚ) ≤ (u : ℚ) * (3002 - (u : ℚ)) := mul_nonneg hu_q_nn (by linarith)
      have h4 : P - D = 2 + (u : ℚ) * (3002 - (u : ℚ)) := by dsimp [P, D]; ring
      linarith
    have hnegD_le_P : -D ≤ P := by
      have h1 : (0 : ℚ) ≤ (3000 - (u : ℚ)) * ((u : ℚ) + 2) :=
        mul_nonneg (by linarith) (by linarith)
      have h2 : P + D = (3000 - (u : ℚ)) * ((u : ℚ) + 2) := by dsimp [P, D]; ring
      linarith
    have hPm1 : ((u : ℚ) + 2) * ((3000 : ℚ) - (u : ℚ)) = P + D := by dsimp [P, D]; ring
    have hPp1 : (u : ℚ) * ((3002 : ℚ) - (u : ℚ)) = P - D - 2 := by dsimp [P, D]; ring
    rw [hPm1, hPp1]
    have hw_lo_q : (13 : ℚ) * (R : ℚ) ≤ 98 * (w : ℚ) + 98 * 3001 := by
      exact_mod_cast (by omega : 13 * R ≤ 98 * w + 98 * 3001)
    have hw_hi_q : 98 * (w : ℚ) ≤ 13 * (R : ℚ) := by
      exact_mod_cast (by omega : 98 * w ≤ 13 * R)
    have hR_q : (20000000 : ℚ) ≤ (R : ℚ) := by exact_mod_cast hR
    set A : ℚ := (w : ℚ) * alpha_q⁻¹
    set B : ℚ := 3 * ((R : ℚ) - (w : ℚ)) * alpha_q
    set C : ℚ := 2 * (w : ℚ)
    set lam : ℚ := ((23 : ℚ) / 16 + 1 / 5000) * (R : ℚ)
    have hA_lo : lam + 2 * B / 3001 ≤ 2 * A + C := by
      dsimp [A, B, C, lam]; unfold alpha_q; linarith
    have hB_lo : lam + 2 * B / 3001 ≤ 2 * B + C := by
      dsimp [A, B, C, lam]; unfold alpha_q; linarith
    have hB_nn : 0 ≤ B := by
      dsimp [B]; unfold alpha_q; linarith
    have h2B_le : 2 * B ≤ (2 * B / 3001) * P := by
      have := mul_le_mul_of_nonneg_left hP_ge (by linarith : (0 : ℚ) ≤ 2 * B / 3001)
      linarith
    have hP_pos : 0 ≤ P := by linarith
    have hstep : (lam + 2 * B / 3001) * P ≤ (A + B + C) * P + (A - B) * D := by
      by_cases hAB : 0 ≤ A - B
      · have h1 : -(A - B) * P ≤ (A - B) * D := by
          have := mul_le_mul_of_nonneg_left hnegD_le_P hAB
          linarith
        have h2 : (lam + 2 * B / 3001) * P ≤ (2 * B + C) * P :=
          mul_le_mul_of_nonneg_right hB_lo hP_pos
        linarith
      · have hBA : 0 ≤ B - A := by linarith
        have h1 : -(B - A) * P ≤ (A - B) * D := by
          have := mul_le_mul_of_nonneg_left hD_le_P hBA
          linarith
        have h2 : (lam + 2 * B / 3001) * P ≤ (2 * A + C) * P :=
          mul_le_mul_of_nonneg_right hA_lo hP_pos
        linarith
    have hrew : A * (P + D) + C * P + B * (P - D - 2) =
        (A + B + C) * P + (A - B) * D - 2 * B := by ring
    change lam * P ≤ A * (P + D) + C * P + B * (P - D - 2)
    rw [hrew]
    linarith
  · have hzero : tentG R w = 0 := by
      unfold tentG
      rw [← hr_def, ite_eq_right_iff.mpr (fun h => absurd h hwin)]
    rw [hzero, mul_zero, mul_zero, add_zero]
    have h1 := tentG_nonneg R (w - 1)
    have h2 := tentG_nonneg R (w + 1)
    positivity

end TestFunction

section MainTheorem

lemma wt_update_eq_sub_one {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {R : ℕ} (x : Fin R → F) (l : Fin R) (c : F)
    (hl : x l ≠ 0) (hc : x l + c = 0) : wt (Function.update x l (x l + c)) = wt x - 1 := by
  unfold wt
  have hset : Finset.univ.filter (fun i : Fin R => Function.update x l (x l + c) i ≠ 0) =
      (Finset.univ.filter (fun i : Fin R => x i ≠ 0)).erase l := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hil : i = l
    · subst hil; simp [hc]
    · simp [hil]
  rw [hset, Finset.card_erase_of_mem]
  simp [hl]

lemma wt_update_eq_self {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {R : ℕ} (x : Fin R → F) (l : Fin R) (c : F)
    (hl : x l ≠ 0) (hc : x l + c ≠ 0) : wt (Function.update x l (x l + c)) = wt x := by
  unfold wt
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hil : i = l
  · subst hil; simp [hl, hc]
  · simp [hil]

lemma wt_update_eq_add_one {F : Type} [Field F] [DecidableEq F]
    {R : ℕ} (x : Fin R → F) (l : Fin R) (c : F)
    (hl : x l = 0) (hc : c ≠ 0) : wt (Function.update x l (x l + c)) = wt x + 1 := by
  have hupd : x l + c ≠ 0 := by rw [hl, zero_add]; exact hc
  unfold wt
  have hset : Finset.univ.filter (fun i : Fin R => Function.update x l (x l + c) i ≠ 0) =
      insert l (Finset.univ.filter (fun i : Fin R => x i ≠ 0)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hil : i = l
    · subst hil; simp [hupd]
    · simp [hil]
  rw [hset, Finset.card_insert_of_notMem]
  simp [hl]

lemma adj_radial {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 4) {R : ℕ} (g : ℕ → ℚ) (x : Fin R → F) :
    adj (fun z => g (wt z)) x =
      (wt x : ℚ) * g (wt x - 1) + 2 * (wt x : ℚ) * g (wt x) +
      3 * ((R - wt x : ℕ) : ℚ) * g (wt x + 1) := by
  unfold adj
  let nz : Finset F := Finset.univ.filter (fun a : F => a ≠ 0)
  have hnz_card : nz.card = 3 := by
    have hfilt : nz = (Finset.univ : Finset F).erase 0 := by ext a; simp [nz]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ, hF]
  let S := Finset.univ.filter (fun l : Fin R => x l ≠ 0)
  have hsplit : ∑ l : Fin R, ∑ c ∈ nz, g (wt (Function.update x l (x l + c))) =
      ∑ l ∈ S, ∑ c ∈ nz, g (wt (Function.update x l (x l + c))) +
      ∑ l ∈ (Finset.univ : Finset (Fin R)) \ S, ∑ c ∈ nz, g (wt (Function.update x l (x l + c))) :=
    by rw [add_comm]; exact (Finset.sum_sdiff (Finset.subset_univ S)).symm
  rw [hsplit]
  have h1 : ∑ l ∈ S, ∑ c ∈ nz, g (wt (Function.update x l (x l + c))) =
      (wt x : ℚ) * g (wt x - 1) + 2 * (wt x : ℚ) * g (wt x) := by
    have hinner : ∀ l ∈ S,
        ∑ c ∈ nz, g (wt (Function.update x l (x l + c))) = g (wt x - 1) + 2 * g (wt x) := by
      intro l hl
      have hxl : x l ≠ 0 := (Finset.mem_filter.mp hl).2
      have hmem : x l ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxl⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      have h0 : g (wt (Function.update x l (x l + x l))) = g (wt x - 1) := by
        rw [wt_update_eq_sub_one x l (x l) hxl (add_self_eq_zero hF (x l))]
      have hrest : ∑ c ∈ nz.erase (x l), g (wt (Function.update x l (x l + c))) = 2 * g (wt x) := by
        have hc : ∀ c ∈ nz.erase (x l), g (wt (Function.update x l (x l + c))) = g (wt x) := by
          intro c hc
          have hne : c ≠ x l := (Finset.mem_erase.mp hc).1
          have hadd_ne : x l + c ≠ 0 := by
            intro hzero
            apply hne
            calc c = 0 + c := (zero_add _).symm
              _ = (x l + x l) + c := by rw [add_self_eq_zero hF]
              _ = x l + (x l + c) := add_assoc _ _ _
              _ = x l + 0 := by rw [hzero]
              _ = x l := add_zero _
          rw [wt_update_eq_self x l c hxl hadd_ne]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_erase_of_mem hmem, hnz_card,
          nsmul_eq_mul]
        norm_num
      rw [h0, hrest]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    have hS : S.card = wt x := rfl
    rw [hS]
    ring
  have h2 : ∑ l ∈ (Finset.univ : Finset (Fin R)) \ S,
      ∑ c ∈ nz, g (wt (Function.update x l (x l + c))) =
      3 * ((R - wt x : ℕ) : ℚ) * g (wt x + 1) := by
    have hinner : ∀ l ∈ (Finset.univ : Finset (Fin R)) \ S,
        ∑ c ∈ nz, g (wt (Function.update x l (x l + c))) = 3 * g (wt x + 1) := by
      intro l hl
      have hl0 : x l = 0 := by
        have hnot : l ∉ S := (Finset.mem_sdiff.mp hl).2
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hne⟩)
      have hc : ∀ c ∈ nz, g (wt (Function.update x l (x l + c))) = g (wt x + 1) := by
        intro c hc
        exact congrArg g (wt_update_eq_add_one x l c hl0 (Finset.mem_filter.mp hc).2)
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hnz_card, nsmul_eq_mul]
      norm_num
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ : Finset (Fin R)) \ S).card = R - wt x := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      rfl
    rw [hcard]
    ring
  rw [h1, h2]

lemma ball_card_chernoff {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 4) (R r : ℕ) (t : ℚ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t ^ r * ((Finset.univ.filter (fun x : Fin R → F => wt x ≤ r)).card : ℚ) ≤ (1 + 3 * t) ^ R := by
  let B := Finset.univ.filter (fun x : Fin R → F => wt x ≤ r)
  have hpow : ∀ x ∈ B, t ^ r ≤ t ^ wt x := by
    intro x hx
    have hwx : wt x ≤ r := (Finset.mem_filter.mp hx).2
    exact pow_le_pow_of_le_one ht0.le ht1 hwx
  have hsumB : t ^ r * (B.card : ℚ) ≤ ∑ x ∈ B, t ^ wt x := by
    calc t ^ r * (B.card : ℚ) = ∑ _x ∈ B, t ^ r := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ B, t ^ wt x := Finset.sum_le_sum hpow
  have hsumAll : ∑ x ∈ B, t ^ wt x ≤ ∑ x : Fin R → F, t ^ wt x :=
    Finset.sum_le_univ_sum_of_nonneg (fun x => by positivity)
  have heval : ∑ x : Fin R → F, t ^ wt x = (1 + 3 * t) ^ R := by
    have hprod : ∀ x : Fin R → F, t ^ wt x = ∏ l : Fin R, (if x l = 0 then (1 : ℚ) else t) := by
      intro x
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
      rfl
    simp_rw [hprod]
    have hps : (∏ _l : Fin R, ∑ a : F, (if a = 0 then (1 : ℚ) else t)) =
        ∑ x : Fin R → F, ∏ l : Fin R, (if x l = 0 then (1 : ℚ) else t) :=
      Fintype.prod_sum (fun (_l : Fin R) (a : F) => if a = 0 then (1 : ℚ) else t)
    rw [← hps]
    have h1 : ∑ a : F, (if a = 0 then (1 : ℚ) else t) = 1 + 3 * t := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
      simp only [ite_true]
      have hrest : ∑ a ∈ (Finset.univ : Finset F).erase 0, (if a = 0 then (1 : ℚ) else t) = 3 * t := by
        have hc : ∀ a ∈ (Finset.univ : Finset F).erase 0, (if a = 0 then (1 : ℚ) else t) = t := by
          intro a ha; simp [(Finset.mem_erase.mp ha).1]
        rw [Finset.sum_congr rfl hc, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ, hF, nsmul_eq_mul]
        norm_num
      rw [hrest]
    simp [h1]
  linarith

lemma vol_const_ineq :
    (98 : ℚ) ^ 98 * (3 : ℚ) ^ 13 < (4 : ℚ) ^ 38 * (13 : ℚ) ^ 13 * (85 : ℚ) ^ 85 := by
  norm_num

lemma rowd74c_gf4_mrrw1 :
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      Fintype.card F = 4 →
      ∃ M0 : ℕ, ∀ (M R : ℕ), M0 ≤ M →
        ∀ (A : Fin R → Fin M → F),
          (∀ (x : Fin M → F), (∃ i : Fin M, x i ≠ 0) →
            M ≤ (Finset.univ.filter (fun l : Fin R => (∑ i : Fin M, A l i * x i) ≠ 0)).card) →
          64 * M ≤ 25 * R := by
  intro F _ _ _ hF
  refine ⟨20000000, ?_⟩
  intro M R hM0 A hdist
  by_contra hlt
  push Not at hlt
  have hMpos : 0 < M := by omega
  have hMR : M ≤ R := by
    let e0 : Fin M → F := fun i => if i = ⟨0, hMpos⟩ then 1 else 0
    have he0 : ∃ i : Fin M, e0 i ≠ 0 := ⟨⟨0, hMpos⟩, by simp [e0]⟩
    have h1 := hdist e0 he0
    have h2 : (Finset.univ.filter (fun l : Fin R => (∑ i : Fin M, A l i * e0 i) ≠ 0)).card ≤ R := by
      calc _ ≤ (Finset.univ : Finset (Fin R)).card := Finset.card_filter_le _ _
        _ = R := by simp
    omega
  have hR0 : 20000000 ≤ R := by omega
  have hinj : ∀ x : Fin M → F, enc A x = 0 → x = 0 := by
    intro x hx
    by_contra hne
    have hex : ∃ i : Fin M, x i ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    have hd := hdist x hex
    have h0 : (Finset.univ.filter (fun l : Fin R => (∑ i : Fin M, A l i * x i) ≠ 0)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro l _
      simpa [enc] using congrFun hx l
    omega
  set r := (13 * R) / 98 with hr_def
  let f : (Fin R → F) → ℚ := fun x => tentG R (wt x)
  let Ff : (Fin R → F) → ℚ := fun x => ∑ u ∈ dualSet A, f (x + u)
  have hf_nn : ∀ x, 0 ≤ f x := fun x => tentG_nonneg R (wt x)
  have hFf_nn : ∀ x, 0 ≤ Ff x := fun x => Finset.sum_nonneg (fun u _ => hf_nn _)
  -- Step 1: Pointwise eigenvalue lower bound on f, then on Ff
  set lam : ℚ := ((23 : ℚ) / 16 + 1 / 5000) * (R : ℚ)
  have hf_eig : ∀ x : Fin R → F, lam * f x ≤ adj f x := by
    intro x
    change lam * tentG R (wt x) ≤ adj (fun z => tentG R (wt z)) x
    rw [adj_radial hF (tentG R) x]
    have hwx : wt x ≤ R := by
      unfold wt
      calc _ ≤ (Finset.univ : Finset (Fin R)).card := Finset.card_filter_le _ _
        _ = R := by simp
    exact tentG_eigen_ineq hR0 hwx
  have hFf_eig : ∀ x : Fin R → F, lam * Ff x ≤ adj Ff x := by
    intro x
    have hadj_shift : adj Ff x = ∑ u ∈ dualSet A, adj f (x + u) := by
      unfold adj Ff
      calc ∑ l : Fin R, ∑ c ∈ Finset.univ.filter (fun a : F => a ≠ 0),
              ∑ u ∈ dualSet A, f (Function.update x l (x l + c) + u)
          = ∑ l : Fin R, ∑ u ∈ dualSet A,
              ∑ c ∈ Finset.univ.filter (fun a : F => a ≠ 0), f (Function.update x l (x l + c) + u) := by
            refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
        _ = ∑ u ∈ dualSet A, ∑ l : Fin R,
              ∑ c ∈ Finset.univ.filter (fun a : F => a ≠ 0), f (Function.update x l (x l + c) + u) :=
            Finset.sum_comm
        _ = ∑ u ∈ dualSet A, ∑ l : Fin R,
              ∑ c ∈ Finset.univ.filter (fun a : F => a ≠ 0), f (Function.update (x + u) l ((x + u) l + c)) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun l _ =>
              Finset.sum_congr rfl fun c _ => ?_
            congr 1
            funext i
            by_cases hil : i = l
            · subst hil; simp only [Pi.add_apply, Function.update_self]; ring
            · simp [Function.update_of_ne hil]
    rw [hadj_shift, Finset.mul_sum]
    exact Finset.sum_le_sum (fun u _ => hf_eig _)
  have hlower : lam * ∑ x : Fin R → F, (Ff x) ^ 2 ≤ ∑ x : Fin R → F, Ff x * adj Ff x := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    calc lam * (Ff x) ^ 2 = Ff x * (lam * Ff x) := by ring
      _ ≤ Ff x * adj Ff x := mul_le_mul_of_nonneg_left (hFf_eig x) (hFf_nn x)
  -- Step 2: Fourier upper bound on Ff
  have hFhat_zero_outside : ∀ y : Fin R → F, (∀ x : Fin M → F, enc A x ≠ y) → fhat Ff y = 0 := by
    intro y hy
    unfold fhat Ff
    have h1 : ∀ x : Fin R → F,
        (∑ u ∈ dualSet A, f (x + u)) * chi (dot x y) =
        ∑ u ∈ dualSet A, f (x + u) * chi (dot x y) :=
      fun x => Finset.sum_mul _ _ _
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hshift : ∀ u ∈ dualSet A,
        ∑ x : Fin R → F, f (x + u) * chi (dot x y) =
        chi (dot u y) * fhat f y := by
      intro u _
      unfold fhat
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight u) _ _ fun x => ?_
      dsimp
      rw [dot_add_left, chi_add hF]
      have hchi2 : chi (dot u y) * chi (dot u y) = 1 := by
        unfold chi; split_ifs <;> norm_num
      calc f (x + u) * chi (dot x y)
          = f (x + u) * chi (dot x y) * (chi (dot u y) * chi (dot u y)) := by
              rw [hchi2, mul_one]
        _ = chi (dot u y) * (f (x + u) * (chi (dot x y) * chi (dot u y))) := by ring
    rw [Finset.sum_congr rfl hshift, ← Finset.sum_mul,
      sum_dual_chi_eq_zero_of_not_in_range hF A hinj y hy, zero_mul]
  have hupper : (4 : ℚ) ^ R * ∑ x : Fin R → F, Ff x * adj Ff x ≤
      (3 * (R : ℚ) - 4 * (M : ℚ)) * ((4 : ℚ) ^ R * ∑ x : Fin R → F, (Ff x) ^ 2) +
      4 * (M : ℚ) * (fhat Ff 0) ^ 2 := by
    rw [← adj_fourier hF Ff, ← parseval hF Ff]
    have hterm : ∀ y : Fin R → F,
        (3 * (R : ℚ) - 4 * (wt y : ℚ)) * (fhat Ff y) ^ 2 ≤
        (3 * (R : ℚ) - 4 * (M : ℚ)) * (fhat Ff y) ^ 2 +
          if y = 0 then 4 * (M : ℚ) * (fhat Ff y) ^ 2 else 0 := by
      intro y
      by_cases hy0 : y = 0
      · subst hy0
        have hwt0 : wt (0 : Fin R → F) = 0 := by simp [wt]
        rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), hwt0]
        push_cast
        linarith
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hy0), add_zero]
        by_cases hmem : ∃ x : Fin M → F, enc A x = y
        · rcases hmem with ⟨x, rfl⟩
          have hxne : ∃ i : Fin M, x i ≠ 0 := by
            by_contra h; push Not at h
            have : enc A x = 0 := by funext l; simp [enc, h]
            exact hy0 this
          have hwtM : M ≤ wt (enc A x) := hdist x hxne
          have hwtMq : (M : ℚ) ≤ (wt (enc A x) : ℚ) := by exact_mod_cast hwtM
          nlinarith [sq_nonneg (fhat Ff (enc A x))]
        · push Not at hmem
          rw [hFhat_zero_outside y hmem]
          simp
    calc ∑ y : Fin R → F, (3 * (R : ℚ) - 4 * (wt y : ℚ)) * (fhat Ff y) ^ 2
        ≤ ∑ y : Fin R → F, ((3 * (R : ℚ) - 4 * (M : ℚ)) * (fhat Ff y) ^ 2 +
            if y = 0 then 4 * (M : ℚ) * (fhat Ff y) ^ 2 else 0) :=
          Finset.sum_le_sum (fun y _ => hterm y)
      _ = (3 * (R : ℚ) - 4 * (M : ℚ)) * ∑ y : Fin R → F, (fhat Ff y) ^ 2 +
            4 * (M : ℚ) * (fhat Ff 0) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp
  -- Step 3: Relate Ff sums to f sums
  have hFf_sum : fhat Ff 0 = ((dualSet A).card : ℚ) * ∑ x : Fin R → F, f x := by
    unfold fhat Ff
    have hchi0 : ∀ x : Fin R → F, chi (dot x 0) = 1 := fun x => by simp [dot, chi_zero]
    simp_rw [hchi0, mul_one]
    rw [Finset.sum_comm]
    have hshift : ∀ u ∈ dualSet A, ∑ x : Fin R → F, f (x + u) = ∑ x : Fin R → F, f x := by
      intro u _
      exact Fintype.sum_equiv (Equiv.addRight u) _ _ (fun _ => rfl)
    rw [Finset.sum_congr rfl hshift, Finset.sum_const, nsmul_eq_mul]
  have hFf_sq_ge : ((dualSet A).card : ℚ) * ∑ x : Fin R → F, (f x) ^ 2 ≤
      ∑ x : Fin R → F, (Ff x) ^ 2 := by
    have hpt : ∀ x : Fin R → F, ∑ u ∈ dualSet A, (f (x + u)) ^ 2 ≤ (Ff x) ^ 2 := by
      intro x
      unfold Ff
      rw [sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun u hu => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun v _ => hf_nn _) hu) (hf_nn _)
    calc ((dualSet A).card : ℚ) * ∑ x : Fin R → F, (f x) ^ 2
        = ∑ u ∈ dualSet A, ∑ x : Fin R → F, (f (x + u)) ^ 2 := by
          have hshift : ∀ u ∈ dualSet A,
              ∑ x : Fin R → F, (f (x + u)) ^ 2 = ∑ x : Fin R → F, (f x) ^ 2 :=
            fun u _ => Fintype.sum_equiv (Equiv.addRight u) _ _ (fun _ => rfl)
          rw [Finset.sum_congr rfl hshift, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ x : Fin R → F, ∑ u ∈ dualSet A, (f (x + u)) ^ 2 := Finset.sum_comm
      _ ≤ ∑ x : Fin R → F, (Ff x) ^ 2 := Finset.sum_le_sum (fun x _ => hpt x)
  -- Step 4: Cauchy-Schwarz on B(0, r)
  let B := Finset.univ.filter (fun x : Fin R → F => wt x ≤ r)
  have hf_sum_B : ∑ x : Fin R → F, f x = ∑ x ∈ B, f x := by
    symm
    refine Finset.sum_subset (Finset.subset_univ B) fun x _ hx => ?_
    have hgt : r < wt x := by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
      exact hx
    exact tentG_eq_zero_of_gt hgt
  have hCS : (∑ x : Fin R → F, f x) ^ 2 ≤ (B.card : ℚ) * ∑ x : Fin R → F, (f x) ^ 2 := by
    rw [hf_sum_B]
    have h1 : (∑ x ∈ B, f x) ^ 2 ≤ (∑ _x ∈ B, (1 : ℚ) ^ 2) * ∑ x ∈ B, (f x) ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℚ)) f
    have h2 : ∑ x ∈ B, (f x) ^ 2 ≤ ∑ x : Fin R → F, (f x) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg (fun x => sq_nonneg _)
    have hB_card : ∑ _x ∈ B, (1 : ℚ) ^ 2 = (B.card : ℚ) := by simp
    rw [hB_card] at h1
    calc (∑ x ∈ B, f x) ^ 2 ≤ (B.card : ℚ) * ∑ x ∈ B, (f x) ^ 2 := h1
      _ ≤ (B.card : ℚ) * ∑ x : Fin R → F, (f x) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  -- Step 5: Positivity of ∑ f(x)^2
  have hf_sq_pos : 0 < ∑ x : Fin R → F, (f x) ^ 2 := by
    let xr : Fin R → F := fun i => if i.val < r then 1 else 0
    have hxr_wt : wt xr = r := by
      unfold wt
      have hfilt : Finset.univ.filter (fun i : Fin R => xr i ≠ 0) =
          Finset.univ.filter (fun i : Fin R => i.val < r) := by
        ext i; simp [xr]
      rw [hfilt]
      have hr_le_R : r ≤ R := by omega
      have hcard : (Finset.univ.filter (fun i : Fin R => i.val < r)).card =
          (Finset.range r).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr hi
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro k hk
          have hkr : k < r := Finset.mem_range.mp hk
          exact ⟨⟨k, by omega⟩, by simp [hkr], rfl⟩
      rw [hcard, Finset.card_range]
    have hfxr_pos : 0 < (f xr) ^ 2 := by
      have : 0 < f xr := by
        change 0 < tentG R (wt xr)
        rw [hxr_wt]
        exact tentG_pos_at_r hR0
      positivity
    have hle : (f xr) ^ 2 ≤ ∑ x : Fin R → F, (f x) ^ 2 :=
      Finset.single_le_sum (f := fun x => (f x) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ xr)
    linarith
  -- Step 6: Combine lower & upper bounds to get 4^M ≤ 20000 * B.card
  have hlt_q : 25 * (R : ℚ) < 64 * (M : ℚ) := by exact_mod_cast hlt
  have hgap : (1 : ℚ) / 5000 * (R : ℚ) ≤ lam - (3 * (R : ℚ) - 4 * (M : ℚ)) := by
    dsimp [lam]; linarith
  have h4R_pos : (0 : ℚ) < (4 : ℚ) ^ R := by positivity
  have hdual_pos : (0 : ℚ) < ((dualSet A).card : ℚ) := by
    have : 0 < (dualSet A).card := Finset.card_pos.mpr ⟨0, dualSet_zero_mem A⟩
    exact_mod_cast this
  have hcomb : (1 : ℚ) / 5000 * (R : ℚ) * (4 : ℚ) ^ R * (((dualSet A).card : ℚ) * ∑ x, (f x) ^ 2) ≤
      4 * (M : ℚ) * (((dualSet A).card : ℚ) ^ 2 * ((B.card : ℚ) * ∑ x, (f x) ^ 2)) := by
    have h1 : (lam - (3 * (R : ℚ) - 4 * (M : ℚ))) * ((4 : ℚ) ^ R * ∑ x, (Ff x) ^ 2) ≤
        4 * (M : ℚ) * (fhat Ff 0) ^ 2 := by
      have hlow2 : lam * ((4 : ℚ) ^ R * ∑ x, (Ff x) ^ 2) ≤
          (4 : ℚ) ^ R * ∑ x, Ff x * adj Ff x := by
        nlinarith
      linarith
    have h2 : (1 : ℚ) / 5000 * (R : ℚ) * ((4 : ℚ) ^ R * (((dualSet A).card : ℚ) * ∑ x, (f x) ^ 2)) ≤
        (lam - (3 * (R : ℚ) - 4 * (M : ℚ))) * ((4 : ℚ) ^ R * ∑ x, (Ff x) ^ 2) := by
      have hsq_nn : 0 ≤ (4 : ℚ) ^ R * (((dualSet A).card : ℚ) * ∑ x, (f x) ^ 2) := by positivity
      have hgap_nn : 0 ≤ lam - (3 * (R : ℚ) - 4 * (M : ℚ)) := by linarith [show (0 : ℚ) ≤ (R : ℚ) by positivity]
      have h3 : (4 : ℚ) ^ R * (((dualSet A).card : ℚ) * ∑ x, (f x) ^ 2) ≤
          (4 : ℚ) ^ R * ∑ x, (Ff x) ^ 2 := mul_le_mul_of_nonneg_left hFf_sq_ge h4R_pos.le
      calc _ ≤ (lam - (3 * (R : ℚ) - 4 * (M : ℚ))) * ((4 : ℚ) ^ R * (((dualSet A).card : ℚ) * ∑ x, (f x) ^ 2)) :=
              mul_le_mul_of_nonneg_right hgap hsq_nn
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 hgap_nn
    have h3 : 4 * (M : ℚ) * (fhat Ff 0) ^ 2 ≤
        4 * (M : ℚ) * (((dualSet A).card : ℚ) ^ 2 * ((B.card : ℚ) * ∑ x, (f x) ^ 2)) := by
      rw [hFf_sum, mul_pow]
      have hMnn : (0 : ℚ) ≤ 4 * (M : ℚ) * ((dualSet A).card : ℚ) ^ 2 := by positivity
      nlinarith
    linarith
  have h4M_le_B : (4 : ℚ) ^ M ≤ 20000 * (B.card : ℚ) := by
    have hdc := dualSet_card hF A hinj
    have hMRq : (M : ℚ) ≤ (R : ℚ) := by exact_mod_cast hMR
    have hRpos : (0 : ℚ) < (R : ℚ) := by exact_mod_cast (by omega : 0 < R)
    have hfac_pos : (0 : ℚ) < ((dualSet A).card : ℚ) ^ 2 * ∑ x, (f x) ^ 2 := by positivity
    have hstep1 : (1 : ℚ) / 5000 * (R : ℚ) * (4 : ℚ) ^ M * (((dualSet A).card : ℚ) ^ 2 * ∑ x, (f x) ^ 2) ≤
        4 * (M : ℚ) * (B.card : ℚ) * (((dualSet A).card : ℚ) ^ 2 * ∑ x, (f x) ^ 2) := by
      calc (1 : ℚ) / 5000 * (R : ℚ) * (4 : ℚ) ^ M * (((dualSet A).card : ℚ) ^ 2 * ∑ x, (f x) ^ 2)
          = (1 : ℚ) / 5000 * (R : ℚ) * (((dualSet A).card : ℚ) * (4 : ℚ) ^ M) *
              (((dualSet A).card : ℚ) * ∑ x, (f x) ^ 2) := by ring
        _ = (1 : ℚ) / 5000 * (R : ℚ) * (4 : ℚ) ^ R * (((dualSet A).card : ℚ) * ∑ x, (f x) ^ 2) := by rw [hdc]
        _ ≤ 4 * (M : ℚ) * (((dualSet A).card : ℚ) ^ 2 * ((B.card : ℚ) * ∑ x, (f x) ^ 2)) := hcomb
        _ = 4 * (M : ℚ) * (B.card : ℚ) * (((dualSet A).card : ℚ) ^ 2 * ∑ x, (f x) ^ 2) := by ring
    have hstep2 : (1 : ℚ) / 5000 * (R : ℚ) * (4 : ℚ) ^ M ≤ 4 * (M : ℚ) * (B.card : ℚ) :=
      le_of_mul_le_mul_right hstep1 hfac_pos
    have hBnn : (0 : ℚ) ≤ (B.card : ℚ) := Nat.cast_nonneg _
    have hstep3 : (1 : ℚ) / 5000 * (R : ℚ) * (4 : ℚ) ^ M ≤ 4 * (R : ℚ) * (B.card : ℚ) := by
      nlinarith
    nlinarith
  -- Step 7: Chernoff volume bound gives (B.card)^98 ≤ 4^(38 * R)
  have hB98 : ((B.card : ℚ)) ^ 98 ≤ (4 : ℚ) ^ (38 * R) := by
    have hch := ball_card_chernoff hF R r ((13 : ℚ) / 255) (by norm_num) (by norm_num)
    have h1t : (1 : ℚ) + 3 * ((13 : ℚ) / 255) = 98 / 85 := by norm_num
    rw [h1t] at hch
    have hB_le : (B.card : ℚ) ≤ (98 / 85 : ℚ) ^ R * (255 / 13 : ℚ) ^ r := by
      have hinv : ((13 : ℚ) / 255) ^ r * ((255 : ℚ) / 13) ^ r = 1 := by
        rw [← mul_pow]; norm_num
      calc (B.card : ℚ) = ((255 : ℚ) / 13) ^ r * (((13 : ℚ) / 255) ^ r * (B.card : ℚ)) := by
              rw [← mul_assoc, mul_comm ((255 / 13 : ℚ) ^ r), hinv, one_mul]
        _ ≤ ((255 : ℚ) / 13) ^ r * (98 / 85 : ℚ) ^ R :=
              mul_le_mul_of_nonneg_left hch (by positivity)
        _ = (98 / 85 : ℚ) ^ R * (255 / 13 : ℚ) ^ r := mul_comm _ _
    have hB98_1 : ((B.card : ℚ)) ^ 98 ≤ ((98 / 85 : ℚ) ^ R * (255 / 13 : ℚ) ^ r) ^ 98 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le 98
    have h98r : 98 * r ≤ 13 * R := by omega
    have hrpow : ((255 / 13 : ℚ) ^ r) ^ 98 ≤ ((255 / 13 : ℚ) ^ 13) ^ R := by
      rw [← pow_mul, ← pow_mul, mul_comm r 98]
      exact pow_le_pow_right₀ (by norm_num) h98r
    have hbase : (98 / 85 : ℚ) ^ 98 * (255 / 13 : ℚ) ^ 13 ≤ (4 : ℚ) ^ 38 := by
      have h255 : (255 : ℚ) = 3 * 85 := by norm_num
      rw [h255, div_pow, div_pow, mul_pow]
      have h85 : (0 : ℚ) < (85 : ℚ) ^ 98 := by positivity
      have h13 : (0 : ℚ) < (13 : ℚ) ^ 13 := by positivity
      rw [div_mul_div_comm, div_le_iff₀ (mul_pos h85 h13)]
      have hpow85 : (85 : ℚ) ^ 98 = (85 : ℚ) ^ 85 * (85 : ℚ) ^ 13 := by norm_num
      have h85_13 : (0 : ℚ) < (85 : ℚ) ^ 13 := by positivity
      have hvol : (98 : ℚ) ^ 98 * (3 : ℚ) ^ 13 * (85 : ℚ) ^ 13 <
          (4 : ℚ) ^ 38 * ((85 : ℚ) ^ 85 * (85 : ℚ) ^ 13) * (13 : ℚ) ^ 13 := by
        have hv := vol_const_ineq
        nlinarith
      rw [hpow85]
      linarith
    calc ((B.card : ℚ)) ^ 98
        ≤ ((98 / 85 : ℚ) ^ R * (255 / 13 : ℚ) ^ r) ^ 98 := hB98_1
      _ = ((98 / 85 : ℚ) ^ 98) ^ R * ((255 / 13 : ℚ) ^ r) ^ 98 := by
            rw [mul_pow]; congr 1; rw [← pow_mul, mul_comm R 98, pow_mul]
      _ ≤ ((98 / 85 : ℚ) ^ 98) ^ R * ((255 / 13 : ℚ) ^ 13) ^ R :=
            mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ = ((98 / 85 : ℚ) ^ 98 * (255 / 13 : ℚ) ^ 13) ^ R := (mul_pow _ _ _).symm
      _ ≤ ((4 : ℚ) ^ 38) ^ R := pow_le_pow_left₀ (by positivity) hbase R
      _ = (4 : ℚ) ^ (38 * R) := (pow_mul _ _ _).symm
  -- Step 8: Final exponent contradiction: 4^(98 * M) ≤ 20000^98 * 4^(38 * R), impossible!
  have hfinal : (4 : ℚ) ^ (98 * M) ≤ (20000 : ℚ) ^ 98 * (4 : ℚ) ^ (38 * R) := by
    calc (4 : ℚ) ^ (98 * M) = ((4 : ℚ) ^ M) ^ 98 := by rw [← pow_mul, mul_comm]
      _ ≤ (20000 * (B.card : ℚ)) ^ 98 := pow_le_pow_left₀ (by positivity) h4M_le_B 98
      _ = (20000 : ℚ) ^ 98 * ((B.card : ℚ)) ^ 98 := mul_pow _ _ _
      _ ≤ (20000 : ℚ) ^ 98 * (4 : ℚ) ^ (38 * R) :=
            mul_le_mul_of_nonneg_left hB98 (by positivity)
  have h20000 : (20000 : ℚ) ^ 98 < (4 : ℚ) ^ 784 := by
    have : (20000 : ℚ) < (4 : ℚ) ^ 8 := by norm_num
    calc (20000 : ℚ) ^ 98 < ((4 : ℚ) ^ 8) ^ 98 := pow_lt_pow_left₀ this (by norm_num) (by norm_num)
      _ = (4 : ℚ) ^ 784 := by rw [← pow_mul]
  have hexp : 38 * R + 784 ≤ 98 * M := by omega
  have hcontra : (20000 : ℚ) ^ 98 * (4 : ℚ) ^ (38 * R) < (4 : ℚ) ^ (98 * M) := by
    calc (20000 : ℚ) ^ 98 * (4 : ℚ) ^ (38 * R)
        < (4 : ℚ) ^ 784 * (4 : ℚ) ^ (38 * R) :=
          mul_lt_mul_of_pos_right h20000 (by positivity)
      _ = (4 : ℚ) ^ (38 * R + 784) := by rw [← pow_add, add_comm]
      _ ≤ (4 : ℚ) ^ (98 * M) := pow_le_pow_right₀ (by norm_num) hexp
  linarith

end MainTheorem

end GF4MRRW1
