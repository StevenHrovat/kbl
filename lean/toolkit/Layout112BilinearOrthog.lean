import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Layout 112 Width-3 Bilinear Reader Orthogonality & Basis-Forcing Brick

Reusable toolkit brick (2lb) for width-3 integer bilinear-score readers
(directly motivated by pnp row b556c2da92ba / fabcdff36394 / 0b40f2ec14ee,
Layout 112).

Over V = Fin 3 → ℤ, given bilinear forms C : Fin 3 → (Fin 3 → Fin 3 → ℤ):
1. Exact bilinearity and rank-1 perturbation expansion for score.
2. Rank-1 orthogonal complement in ℤ³: any two vectors orthogonal to a
   linearly independent pair (v₁, v₂) in Fin 3 → ℤ are collinear
   (∀ i j, w₁ i * w₂ j = w₁ j * w₂ i), proved purely over ℤ via the
   3D cross product (no division).
3. Application to Layout 112 1-letter zero conditions:
   - rowVec (C 0) a_N0 and rowVec (C 1) a_N0 are collinear;
   - colVec (C 1) b_N0 and colVec (C 2) b_N0 are collinear;
   - if dA lies in span_ℚ(a_00, a_N0) and dB lies in span_ℚ(b_20, b_N0),
     then score (C 1) (a_N0 + dA) (b_N0 + dB) = score (C 1) dA dB, forcing
     score (C 1) dA dB ≠ 0 (hence dA ≠ 0 and dB ≠ 0);
   - conversely, if dB = 0 and score (C 1) (a_N0 + dA) b_N0 ≠ 0, then
     (a_00, a_N0, dA) are linearly independent over ℤ (a ℚ³-basis).
-/

namespace Layout112BilinearOrthog

abbrev V := Fin 3 → ℤ
abbrev M := Fin 3 → Fin 3 → ℤ

def dot (u v : V) : ℤ := ∑ i : Fin 3, u i * v i

def cross (u v : V) : V
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

def score (C : M) (p q : V) : ℤ :=
  ∑ i : Fin 3, ∑ j : Fin 3, C i j * p i * q j

def rowVec (C : M) (p : V) : V :=
  fun j => ∑ i : Fin 3, C i j * p i

def colVec (C : M) (q : V) : V :=
  fun i => ∑ j : Fin 3, C i j * q j

def LinIndep2 (u v : V) : Prop :=
  ∀ a b : ℤ, (∀ i : Fin 3, a * u i + b * v i = 0) → a = 0 ∧ b = 0

def LinIndep3 (u v w : V) : Prop :=
  ∀ a b c : ℤ, (∀ i : Fin 3, a * u i + b * v i + c * w i = 0) → a = 0 ∧ b = 0 ∧ c = 0

theorem score_eq_dot_rowVec (C : M) (p q : V) :
    score C p q = dot (rowVec C p) q := by
  simp only [score, dot, rowVec, Fin.sum_univ_three]
  ring

theorem score_eq_dot_colVec (C : M) (p q : V) :
    score C p q = dot p (colVec C q) := by
  simp only [score, dot, colVec, Fin.sum_univ_three]
  ring

theorem score_perturb (C : M) (p dA q dB : V) :
    score C (fun i => p i + dA i) (fun j => q j + dB j) =
      score C p q + score C p dB + score C dA q + score C dA dB := by
  simp only [score, Fin.sum_univ_three]
  ring

theorem dot_linComb_zero {w u v z : V} {m a b : ℤ}
    (hm : m ≠ 0) (hu : dot w u = 0) (hv : dot w v = 0)
    (hz : ∀ i : Fin 3, m * z i = a * u i + b * v i) :
    dot w z = 0 := by
  have hmul : m * dot w z = a * dot w u + b * dot w v := by
    simp only [dot, Fin.sum_univ_three]
    have h0 := hz 0
    have h1 := hz 1
    have h2 := hz 2
    linear_combination w 0 * h0 + w 1 * h1 + w 2 * h2
  rw [hu, hv, mul_zero, mul_zero, add_zero] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left hm

theorem cross_ne_zero_of_linIndep2 {u v : V} (h : LinIndep2 u v) :
    ∃ k : Fin 3, cross u v k ≠ 0 := by
  by_contra hall
  push Not at hall
  have h0 : u 1 * v 2 - u 2 * v 1 = 0 := hall 0
  have h1 : u 2 * v 0 - u 0 * v 2 = 0 := hall 1
  have h2 : u 0 * v 1 - u 1 * v 0 = 0 := hall 2
  by_cases hu0 : u 0 = 0
  · by_cases hu1 : u 1 = 0
    · by_cases hu2 : u 2 = 0
      · have := h 1 0 (fun i => by fin_cases i <;> simp [hu0, hu1, hu2])
        omega
      · have hv0 : v 0 = 0 := by
          have : u 2 * v 0 = 0 := by linear_combination h1 + v 2 * hu0
          exact (mul_eq_zero.mp this).resolve_left hu2
        have hv1 : v 1 = 0 := by
          have : u 2 * v 1 = 0 := by linear_combination -h0 + v 2 * hu1
          exact (mul_eq_zero.mp this).resolve_left hu2
        have := h (v 2) (-u 2) (fun i => by fin_cases i <;> simp [hu0, hu1, hv0, hv1, mul_comm])
        exact hu2 (by omega)
    · have := h (v 1) (-u 1) (fun i => by
        fin_cases i
        · show v 1 * u 0 + (-u 1) * v 0 = 0; linear_combination h2
        · show v 1 * u 1 + (-u 1) * v 1 = 0; ring
        · show v 1 * u 2 + (-u 1) * v 2 = 0; linear_combination -h0)
      exact hu1 (by omega)
  · have := h (v 0) (-u 0) (fun i => by
      fin_cases i
      · show v 0 * u 0 + (-u 0) * v 0 = 0; ring
      · show v 0 * u 1 + (-u 0) * v 1 = 0; linear_combination -h2
      · show v 0 * u 2 + (-u 0) * v 2 = 0; linear_combination h1)
    exact hu0 (by omega)

theorem cross_prop_of_orthog {u v w : V}
    (hu : dot w u = 0) (hv : dot w v = 0) :
    ∀ i j : Fin 3, w i * cross u v j = w j * cross u v i := by
  simp only [dot, Fin.sum_univ_three] at hu hv
  have h01 : w 0 * cross u v 1 = w 1 * cross u v 0 := by
    simp only [cross]; linear_combination u 2 * hv - v 2 * hu
  have h02 : w 0 * cross u v 2 = w 2 * cross u v 0 := by
    simp only [cross]; linear_combination v 1 * hu - u 1 * hv
  have h12 : w 1 * cross u v 2 = w 2 * cross u v 1 := by
    simp only [cross]; linear_combination u 0 * hv - v 0 * hu
  intro i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact h01
  · exact h02
  · exact h01.symm
  · rfl
  · exact h12
  · exact h02.symm
  · exact h12.symm
  · rfl

theorem orthog_two_indep_collinear {u v w₁ w₂ : V}
    (hind : LinIndep2 u v)
    (h1u : dot w₁ u = 0) (h1v : dot w₁ v = 0)
    (h2u : dot w₂ u = 0) (h2v : dot w₂ v = 0) :
    ∀ i j : Fin 3, w₁ i * w₂ j = w₁ j * w₂ i := by
  obtain ⟨k, hk⟩ := cross_ne_zero_of_linIndep2 hind
  have p1 := cross_prop_of_orthog h1u h1v
  have p2 := cross_prop_of_orthog h2u h2v
  intro i j
  have hsq : (w₁ i * w₂ j - w₁ j * w₂ i) * (cross u v k * cross u v k) = 0 := by
    have a1 := p1 i k
    have a2 := p1 j k
    have b1 := p2 i k
    have b2 := p2 j k
    have hL : (w₁ i * cross u v k) * (w₂ j * cross u v k) =
        (w₁ j * cross u v k) * (w₂ i * cross u v k) := by
      rw [a1, b2, a2, b1]; ring
    linear_combination hL
  have hkk : cross u v k * cross u v k ≠ 0 := mul_ne_zero hk hk
  have hzero : w₁ i * w₂ j - w₁ j * w₂ i = 0 :=
    (mul_eq_zero.mp hsq).resolve_right hkk
  linarith

theorem layout112_collinear_row_col {C : Fin 3 → M} {a_N0 a_00 b_N0 b_20 : V}
    (hA : LinIndep2 a_00 a_N0) (hB : LinIndep2 b_20 b_N0)
    (h0_NN : score (C 0) a_N0 b_N0 = 0) (h0_N2 : score (C 0) a_N0 b_20 = 0)
    (h1_NN : score (C 1) a_N0 b_N0 = 0) (h1_N2 : score (C 1) a_N0 b_20 = 0)
    (h1_0N : score (C 1) a_00 b_N0 = 0)
    (h2_NN : score (C 2) a_N0 b_N0 = 0) (h2_0N : score (C 2) a_00 b_N0 = 0) :
    (∀ i j : Fin 3, rowVec (C 0) a_N0 i * rowVec (C 1) a_N0 j =
      rowVec (C 0) a_N0 j * rowVec (C 1) a_N0 i) ∧
    (∀ i j : Fin 3, colVec (C 1) b_N0 i * colVec (C 2) b_N0 j =
      colVec (C 1) b_N0 j * colVec (C 2) b_N0 i) := by
  constructor
  · exact orthog_two_indep_collinear hB
      (by rwa [← score_eq_dot_rowVec]) (by rwa [← score_eq_dot_rowVec])
      (by rwa [← score_eq_dot_rowVec]) (by rwa [← score_eq_dot_rowVec])
  · have hd : ∀ (c : Fin 3) (p : V), score (C c) p b_N0 = 0 → dot (colVec (C c) b_N0) p = 0 := by
      intro c p hp
      rw [score_eq_dot_colVec] at hp
      simpa only [dot, mul_comm] using hp
    exact orthog_two_indep_collinear hA
      (hd 1 a_00 h1_0N) (hd 1 a_N0 h1_NN)
      (hd 2 a_00 h2_0N) (hd 2 a_N0 h2_NN)

theorem layout112_c1_in_span_forces_cross_nonzero {C1 : M} {a_N0 a_00 b_N0 b_20 dA dB : V}
    (h1_NN : score C1 a_N0 b_N0 = 0)
    (h1_N2 : score C1 a_N0 b_20 = 0)
    (h1_0N : score C1 a_00 b_N0 = 0)
    (h1_NT : score C1 (fun i => a_N0 i + dA i) (fun j => b_N0 j + dB j) ≠ 0)
    (hdA : ∃ m α β : ℤ, m ≠ 0 ∧ ∀ i : Fin 3, m * dA i = α * a_00 i + β * a_N0 i)
    (hdB : ∃ n γ δ : ℤ, n ≠ 0 ∧ ∀ j : Fin 3, n * dB j = γ * b_20 j + δ * b_N0 j) :
    score C1 dA dB ≠ 0 ∧ dA ≠ 0 ∧ dB ≠ 0 := by
  obtain ⟨m, α, β, hm, hAcomb⟩ := hdA
  obtain ⟨n, γ, δ, hn, hBcomb⟩ := hdB
  have h1_dA_N : score C1 dA b_N0 = 0 := by
    rw [score_eq_dot_colVec]
    have hdot : dot (colVec C1 b_N0) dA = 0 :=
      dot_linComb_zero hm
        (by rw [score_eq_dot_colVec] at h1_0N; simpa only [dot, mul_comm] using h1_0N)
        (by rw [score_eq_dot_colVec] at h1_NN; simpa only [dot, mul_comm] using h1_NN)
        hAcomb
    simpa only [dot, mul_comm] using hdot
  have h1_N_dB : score C1 a_N0 dB = 0 := by
    rw [score_eq_dot_rowVec]
    exact dot_linComb_zero hn
      (by rwa [← score_eq_dot_rowVec])
      (by rwa [← score_eq_dot_rowVec])
      hBcomb
  rw [score_perturb, h1_NN, h1_N_dB, h1_dA_N, zero_add, zero_add, zero_add] at h1_NT
  refine ⟨h1_NT, ?_, ?_⟩
  · intro h0; apply h1_NT; subst h0; simp [score]
  · intro h0; apply h1_NT; subst h0; simp [score]

theorem layout112_dB_zero_forces_basis {C1 : M} {a_N0 a_00 b_N0 dA : V}
    (hA : LinIndep2 a_00 a_N0)
    (h1_NN : score C1 a_N0 b_N0 = 0)
    (h1_0N : score C1 a_00 b_N0 = 0)
    (h1_NT : score C1 (fun i => a_N0 i + dA i) b_N0 ≠ 0) :
    LinIndep3 a_00 a_N0 dA := by
  intro a b c hcomb
  have hc : c = 0 := by
    by_contra hcn
    have hneg : -c ≠ 0 := neg_ne_zero.mpr hcn
    have hlin : ∀ i : Fin 3, (-c) * dA i = a * a_00 i + b * a_N0 i := by
      intro i; have := hcomb i; linarith
    have hdot : dot (colVec C1 b_N0) dA = 0 :=
      dot_linComb_zero hneg
        (by rw [score_eq_dot_colVec] at h1_0N; simpa only [dot, mul_comm] using h1_0N)
        (by rw [score_eq_dot_colVec] at h1_NN; simpa only [dot, mul_comm] using h1_NN)
        hlin
    have hsdA : score C1 dA b_N0 = 0 := by
      rw [score_eq_dot_colVec]; simpa only [dot, mul_comm] using hdot
    have htot : score C1 (fun i => a_N0 i + dA i) b_N0 = 0 := by
      have hp := score_perturb C1 a_N0 dA b_N0 0
      simp only [Pi.zero_apply, add_zero] at hp
      have hz : score C1 a_N0 0 = 0 := by simp [score]
      have hz2 : score C1 dA 0 = 0 := by simp [score]
      rw [hp, h1_NN, hz, hsdA, hz2]
      ring
    exact h1_NT htot
  subst hc
  have hab := hA a b (fun i => by have := hcomb i; simpa using this)
  exact ⟨hab.1, hab.2, rfl⟩

#print axioms Layout112BilinearOrthog.orthog_two_indep_collinear
#print axioms Layout112BilinearOrthog.layout112_collinear_row_col
#print axioms Layout112BilinearOrthog.layout112_c1_in_span_forces_cross_nonzero
#print axioms Layout112BilinearOrthog.layout112_dB_zero_forces_basis

end Layout112BilinearOrthog
