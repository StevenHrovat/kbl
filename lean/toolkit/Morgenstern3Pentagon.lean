import Mathlib

/-!
# Morgenstern q = 3 auxiliary case: the pentagon calculation (no cancellation across the seam)

Bricks for the pnp hub's D2-9 family ("Morgenstern (1991), TR 91-11 Thm 4.13 (16), auxiliary q=3
pentagon calculation", owner library-3), companion to `Morgenstern3.lean`. Row that needed them:
d0d8d44eec7b (council run-1151, hunt/2026-12-12-1152: mapped and compiled before the take; the one
take answered race-cap, so the proof is staged, not handed in). Its statement is proved at the end
as `row_d0d8d44eec7b`, copied unchanged.

* `word3`: no reduced three-letter word in `A, B, adj A, adj B` is a scalar matrix (36 triples, each
  refuted by one entry that is a nonzero element `a + b x` of `F₃[x] = F₉`).
* `m3W`, `m3W_adj`, `m3W_det`: the four letters, their adjugates (an involution on indices
  `![2,3,0,1]`), and `det = x`.
* `row_d0d8d44eec7b`: rotate once (`D = adj J`), remove the scalar pair `J * adj J = det J • 1`,
  and the middle word would be scalar.

DMP reading [I] (rotation lens, kbl docs/LEARNINGS.md 2026-12-11): a five-step return that closes
across the seam is one rotation of a three-step return plus a scalar pair; the obstruction lives
in the three-step core. Break attempt (council run-1151, brute force over F₉): 0 reduced scalar
3-words; 4 reduced scalar 5-words, all cyclically reduced. Created with AI assistance.
-/

namespace KBL.Morgenstern3

set_option maxHeartbeats 4000000 in
/-- Reduced three-step obstruction for Morgenstern's q = 3 auxiliary case (pnp D2-9 family):
over a field of characteristic 3 with `x ^ 2 = -1`, no product `W i * W j * W k` of three letters
from `A, B, adj A, adj B` (indices 0, 1, 2, 3; `inv` swaps a letter and its adjugate) without an
adjacent letter-adjugate pair is a scalar matrix. Each of the 36 reduced triples is refuted by one
entry that is a nonzero element `a + b x` of `F₃[x] = F₉` (inverse `(a² + b²)(a - b x)`).
Created with AI assistance. -/
theorem word3 {K : Type} [Field K] [CharP K 3] (x : K) (hx : x ^ 2 = -1) :
    ∀ i j k : Fin 4, j ≠ (![2,3,0,1] : Fin 4 → Fin 4) i → k ≠ (![2,3,0,1] : Fin 4 → Fin 4) j →
    ∀ c : K,
      (![!![1,1-x;1,1], !![1,-1-x;x,1], !![1,-(1-x);-1,1], !![1,-(-1-x);-x,1]] :
        Fin 4 → Matrix (Fin 2) (Fin 2) K) i *
      (![!![1,1-x;1,1], !![1,-1-x;x,1], !![1,-(1-x);-1,1], !![1,-(-1-x);-x,1]] :
        Fin 4 → Matrix (Fin 2) (Fin 2) K) j *
      (![!![1,1-x;1,1], !![1,-1-x;x,1], !![1,-(1-x);-1,1], !![1,-(-1-x);-x,1]] :
        Fin 4 → Matrix (Fin 2) (Fin 2) K) k ≠ c • 1 := by
  intro i j k hj hk c heq
  have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  have h01 := congrFun (congrFun heq 0) 1
  have h10 := congrFun (congrFun heq 1) 0
  have hd := (congrFun (congrFun heq 0) 0).trans (congrFun (congrFun heq 1) 1).symm
  simp only [Matrix.smul_apply, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), smul_eq_mul, mul_zero] at h01 h10 hd
  clear heq
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h01 h10 hd hj hk
  case «0».«0».«0» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((-1)*x) * h01 + ((-5) + (1)*x) * hx + ((2) + (1)*x) * h3)
  case «0».«0».«1» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((2)) * h01 + ((-2)) * hx + ((1) + (2)*x) * h3)
  case «0».«0».«3» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((4) + (-4)*x) * h01 + ((-4)*x) * hx + ((-5) + (8)*x) * h3)
  case «0».«1».«0» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((1)) * h10 + (0) * hx + (0) * h3)
  case «0».«1».«1» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((4) + (-2)*x) * h01 + ((-10) + (-4)*x + (2)*x^2) * hx + ((5) + (6)*x) * h3)
  case «0».«1».«2» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((-2)*x) * h01 + ((-2) + (4)*x + (-2)*x^2) * hx + ((1) + (-2)*x) * h3)
  case «0».«3».«0» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((2) + (-4)*x) * h01 + ((-8) + (10)*x + (-4)*x^2) * hx + ((1) + (2)*x) * h3)
  case «0».«3».«2» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((-1)*x) * h01 + ((1) + (-2)*x + (1)*x^2) * hx + ((1)*x) * h3)
  case «0».«3».«3» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((-2)*x) * h01 + ((-2) + (2)*x^2) * hx + ((1) + (2)*x) * h3)
  case «1».«0».«0» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((2)) * h01 + ((-2)) * hx + ((1) + (2)*x) * h3)
  case «1».«0».«1» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((4) + (-4)*x) * h01 + ((-8) + (4)*x) * hx + ((3)) * h3)
  case «1».«0».«3» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((1)) * h01 + ((1)) * hx + ((1)*x) * h3)
  case «1».«1».«0» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((4) + (-2)*x) * h01 + ((-10) + (-4)*x + (2)*x^2) * hx + ((5) + (6)*x) * h3)
  case «1».«1».«1» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((1)) * h01 + ((-2) + (-1)*x) * hx + ((2) + (1)*x) * h3)
  case «1».«1».«2» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((-1)*x) * h01 + ((1) + (-1)*x^2) * hx + ((-1)*x) * h3)
  case «1».«2».«1» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((-1)*x) * h10 + ((1) + (-1)*x + (1)*x^2) * hx + (0) * h3)
  case «1».«2».«2» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((2) + (-2)*x) * h01 + ((2)*x) * hx + ((3) + (-4)*x) * h3)
  case «1».«2».«3» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((2)) * h01 + ((-2)) * hx + ((1) + (-2)*x) * h3)
  case «2».«1».«0» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((-2)*x) * h01 + ((-2) + (4)*x + (-2)*x^2) * hx + ((1) + (-2)*x) * h3)
  case «2».«1».«1» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((-1)*x) * h01 + ((1) + (-1)*x^2) * hx + ((-1)*x) * h3)
  case «2».«1».«2» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((4) + (-2)*x) * h01 + ((10) + (-8)*x + (2)*x^2) * hx + ((1) + (-2)*x) * h3)
  case «2».«2».«1» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((2) + (-2)*x) * h01 + ((2)*x) * hx + ((3) + (-4)*x) * h3)
  case «2».«2».«2» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((-2)*x) * h01 + ((10) + (-2)*x) * hx + ((-3) + (-2)*x) * h3)
  case «2».«2».«3» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((1)) * h01 + ((1)) * hx + ((-1)*x) * h3)
  case «2».«3».«0» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((-1)*x) * h01 + ((1) + (-2)*x + (1)*x^2) * hx + ((1)*x) * h3)
  case «2».«3».«3» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((2) + (-4)*x) * h01 + ((20) + (2)*x + (-4)*x^2) * hx + ((-7) + (-2)*x) * h3)
  case «3».«0».«0» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((4) + (-4)*x) * h01 + ((-4)*x) * hx + ((-5) + (8)*x) * h3)
  case «3».«0».«1» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((1)) * h01 + ((1)) * hx + ((1)*x) * h3)
  case «3».«0».«3» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((-2)*x) * h10 + ((-2) + (2)*x + (-2)*x^2) * hx + ((1)) * h3)
  case «3».«2».«1» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((2)) * h01 + ((-2)) * hx + ((1) + (-2)*x) * h3)
  case «3».«2».«2» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((1)) * h01 + ((1)) * hx + ((-1)*x) * h3)
  case «3».«2».«3» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((2) + (-2)*x) * h01 + ((4) + (-2)*x) * hx + ((-1)) * h3)
  case «3».«3».«0» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((-2)*x) * h01 + ((-2) + (2)*x^2) * hx + ((1) + (2)*x) * h3)
  case «3».«3».«2» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((2) + (-4)*x) * h01 + ((20) + (2)*x + (-4)*x^2) * hx + ((-7) + (-2)*x) * h3)
  case «3».«3».«3» =>
    exact one_ne_zero (show (1:K) = 0 by linear_combination ((2)) * h01 + ((4) + (2)*x) * hx + ((-3) + (-2)*x) * h3)

/-- The four letters `A, B, adj A, adj B` of the D2-9 rows, written out (index 0, 1, 2, 3). -/
def m3W {K : Type} [Field K] (x : K) : Fin 4 → Matrix (Fin 2) (Fin 2) K :=
  ![!![1,1-x;1,1], !![1,-1-x;x,1], !![1,-(1-x);-1,1], !![1,-(-1-x);-x,1]]

theorem m3W_adj {K : Type} [Field K] (x : K) :
    ∀ i : Fin 4, (m3W x i).adjugate = m3W x ((![2,3,0,1] : Fin 4 → Fin 4) i) := by
  intro i
  fin_cases i <;> simp [m3W, Matrix.adjugate_fin_two_of] <;> ring

theorem m3W_det {K : Type} [Field K] (x : K) (hx : x ^ 2 = -1) :
    ∀ i : Fin 4, (m3W x i).det = x := by
  intro i
  fin_cases i <;> simp [m3W, Matrix.det_fin_two_of] <;> linear_combination hx

/-- pnp row d0d8d44eec7b (Morgenstern (1991), TR 91-11 Thm 4.13 (16), auxiliary q = 3 pentagon
calculation), statement copied unchanged. Rotate once: with `D = adj J`, conjugating the scalar
five-step return by `J` and removing the scalar pair `J * adj J = det J • 1` leaves the middle
reduced three-step word `E * F * H` scalar, which `word3` forbids. -/
theorem row_d0d8d44eec7b : ∀ {K : Type} [Field K] [CharP K 3] (x : K), let A : Matrix (Fin 2) (Fin 2) K := !![1,1-x;1,1]; let B : Matrix (Fin 2) (Fin 2) K := !![1,-1-x;x,1]; let S := ({A,B,A.adjugate,B.adjugate} : Set (Matrix (Fin 2) (Fin 2) K)); let O := fun N : Matrix (Fin 2) (Fin 2) K => {M : Matrix (Fin 2) (Fin 2) K | ∃ t : K, t ≠ 0 ∧ M = t • N}; x^2 = -1 → ∀ D ∈ S, ∀ E ∈ S, ∀ F ∈ S, ∀ H ∈ S, ∀ J ∈ S, E ≠ D.adjugate → F ≠ E.adjugate → H ≠ F.adjugate → J ≠ H.adjugate → O (D * E * F * H * J) = O 1 → D ≠ J.adjugate := by
  intro K _ _ x A B S O hx D hD E hE F hF H hH J hJ hED hFE hHF hJH hO hDJ
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact one_ne_zero (by linear_combination hx : (1 : K) = 0)
  have hAadj : A.adjugate = m3W x 2 := by simp [A, m3W, Matrix.adjugate_fin_two_of]
  have hBadj : B.adjugate = m3W x 3 := by simp [B, m3W, Matrix.adjugate_fin_two_of]
  have hmem : ∀ M ∈ S, ∃ i : Fin 4, M = m3W x i := by
    intro M hM
    rcases hM with h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h.trans hAadj⟩
    · rw [Set.mem_singleton_iff] at h
      exact ⟨3, h.trans hBadj⟩
  obtain ⟨e, rfl⟩ := hmem E hE
  obtain ⟨f, rfl⟩ := hmem F hF
  obtain ⟨h, rfl⟩ := hmem H hH
  obtain ⟨j, rfl⟩ := hmem J hJ
  have hfe : f ≠ (![2,3,0,1] : Fin 4 → Fin 4) e := fun hh => hFE (by rw [m3W_adj, hh])
  have hhf : h ≠ (![2,3,0,1] : Fin 4 → Fin 4) f := fun hh => hHF (by rw [m3W_adj, hh])
  have h1mem : (1 : Matrix (Fin 2) (Fin 2) K) ∈ O (D * m3W x e * m3W x f * m3W x h * m3W x j) := by
    rw [hO]; exact ⟨1, one_ne_zero, (one_smul K _).symm⟩
  obtain ⟨t, ht, h1⟩ := h1mem
  set Jm := m3W x j with hJm
  set M := m3W x e * m3W x f * m3W x h with hM
  have hd : Jm.det = x := m3W_det x hx j
  have hP : D * m3W x e * m3W x f * m3W x h * Jm = Jm.adjugate * M * Jm := by
    rw [hDJ, hM]; simp only [mul_assoc]
  rw [hP] at h1
  have key : Jm * (t • (Jm.adjugate * M * Jm)) * Jm.adjugate = (t * x * x) • M := by
    have e1 : Jm * (t • (Jm.adjugate * M * Jm)) * Jm.adjugate
        = t • ((Jm * Jm.adjugate) * M * (Jm * Jm.adjugate)) := by
      rw [Matrix.mul_smul, Matrix.smul_mul]; simp only [mul_assoc]
    rw [e1, Matrix.mul_adjugate, hd]
    rw [Matrix.smul_mul, one_mul, Matrix.mul_smul, mul_one, smul_smul, smul_smul]
  rw [← h1, mul_one, Matrix.mul_adjugate, hd] at key
  have hc : M = ((t * x * x)⁻¹ * x) • (1 : Matrix (Fin 2) (Fin 2) K) := by
    have htxx : t * x * x ≠ 0 := mul_ne_zero (mul_ne_zero ht hx0) hx0
    rw [← smul_smul, key, inv_smul_smul₀ htxx]
  exact word3 x hx e f h hfe hhf _ hc

end KBL.Morgenstern3

#print axioms KBL.Morgenstern3.row_d0d8d44eec7b
