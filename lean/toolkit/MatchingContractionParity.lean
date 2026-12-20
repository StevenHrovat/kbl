import Mathlib

/-!
# MatchingContractionParity (brick 2lf)

DMP / PDL IM frame:
- COUNT: 8n vertices V = Fin (n + n) × Bool × Bool; 4n edges in M_x and 4n edges in M_p (total 8n, always even);
  2^(8n) assignments a : V → Fin 2; global bit-flip involution pairs assignments into 2^(8n - 1) orbits of size 2;
  for x = all-false and p = id, the 4n doubled edges give 4n independent 2-cycles with exact sum 2^(4n).
- WHY-LINKS: grounded in live pnp t2 180p row 28cc8411907e (3-ADIC IP FLOOR top, og-894d150d467f).
  Uses the exact matching-contraction kernel w x p and IP_n target from 28cc8411907e verbatim.
- TICKS: finite sum pairing over Finset.univ via a fixed-point-free involution; clearing odd denominators
  via ∏ j, (c j).den gives an exact integer parity contradiction (even = odd).
- BREAK: the odd-denominator guard is sharp for EVERY n ≥ 1. For x = fun _ => false and p = Equiv.refl _,
  each of the 4n edges of M_x is doubled by M_p, giving 4n independent 2-cycles and
  wZ n (fun _ => false) (Equiv.refl _) = 2^(4*n), so the even-denominator weight c = 1 / 2^(4*n)
  hits 1 = IP_n(all-false). Thus even denominators genuinely escape the pure 2-adic parity obstruction.
-/

namespace MatchingContractionParity

open scoped BigOperators

/-- Vertex set of the matching-contraction kernel from pnp row 28cc8411907e. -/
abbrev V (n : ℕ) := Fin (n + n) × Bool × Bool

/-- Integer-valued term for one assignment a : V n → Fin 2. -/
def termZ (n : ℕ) (x : Fin (n + n) → Bool) (p : Equiv.Perm (V n))
    (a : V n → Fin 2) : ℤ :=
  (∏ i : Fin (n + n), ∏ b : Bool,
    if x i then ((a (i, false, b)).val : ℤ) - (a (i, true, b)).val
    else ((a (i, b, false)).val : ℤ) - (a (i, b, true)).val) *
  (∏ i : Fin (n + n), ∏ b : Bool,
    (((a (p (i, b, false))).val : ℤ) - (a (p (i, b, true))).val))

/-- Integer-valued matching-contraction kernel. -/
def wZ (n : ℕ) (x : Fin (n + n) → Bool) (p : Equiv.Perm (V n)) : ℤ :=
  ∑ a : V n → Fin 2, termZ n x p a

/-- Exact rational matching-contraction kernel from pnp row 28cc8411907e. -/
def wQ (n : ℕ) (x : Fin (n + n) → Bool) (p : Equiv.Perm (V n)) : ℚ :=
  ∑ a : V n → Fin 2,
    (∏ i : Fin (n + n), ∏ b : Bool,
      if x i then ((a (i, false, b)).val : ℚ) - (a (i, true, b)).val
      else ((a (i, b, false)).val : ℚ) - (a (i, b, true)).val) *
    (∏ i : Fin (n + n), ∏ b : Bool,
      (((a (p (i, b, false))).val : ℚ) - (a (p (i, b, true))).val))

/-- Exact IP_n rational target from pnp row 28cc8411907e. -/
def ipQ (n : ℕ) (x : Fin (n + n) → Bool) : ℚ :=
  ∏ k : Fin n, if Bool.and (x (Fin.castAdd n k)) (x (Fin.natAdd n k)) = true then (-1 : ℚ) else 1

/-- Integer IP_n target. -/
def ipZ (n : ℕ) (x : Fin (n + n) → Bool) : ℤ :=
  ∏ k : Fin n, if Bool.and (x (Fin.castAdd n k)) (x (Fin.natAdd n k)) = true then (-1 : ℤ) else 1

theorem wZ_cast (n : ℕ) (x : Fin (n + n) → Bool) (p : Equiv.Perm (V n)) :
    (wZ n x p : ℚ) = wQ n x p := by
  unfold wZ wQ termZ
  push_cast
  rfl

theorem ipZ_cast (n : ℕ) (x : Fin (n + n) → Bool) :
    (ipZ n x : ℚ) = ipQ n x := by
  unfold ipZ ipQ
  push_cast
  rfl

theorem ipZ_abs_one (n : ℕ) (x : Fin (n + n) → Bool) :
    ipZ n x = 1 ∨ ipZ n x = -1 := by
  unfold ipZ
  have h : ∀ s : Finset (Fin n),
      (∏ k ∈ s, if Bool.and (x (Fin.castAdd n k)) (x (Fin.natAdd n k)) = true then (-1 : ℤ) else 1) = 1 ∨
      (∏ k ∈ s, if Bool.and (x (Fin.castAdd n k)) (x (Fin.natAdd n k)) = true then (-1 : ℤ) else 1) = -1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => left; simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      split_ifs <;> rcases ih with h1 | h1 <;> rw [h1] <;> simp
  exact h Finset.univ

theorem ipZ_odd (n : ℕ) (x : Fin (n + n) → Bool) : Odd (ipZ n x) := by
  rcases ipZ_abs_one n x with h | h <;> rw [h]
  · exact ⟨0, by norm_num⟩
  · exact ⟨-1, by norm_num⟩

/-- Bit-flip on Fin 2: 0 ↦ 1, 1 ↦ 0. -/
def flipBit (u : Fin 2) : Fin 2 := ⟨1 - u.val, by omega⟩

theorem flipBit_val (u : Fin 2) : ((flipBit u).val : ℤ) = 1 - (u.val : ℤ) := by
  fin_cases u <;> rfl

theorem flipBit_involutive (u : Fin 2) : flipBit (flipBit u) = u := by
  fin_cases u <;> rfl

theorem flipBit_sub (u v : Fin 2) :
    ((flipBit u).val : ℤ) - (flipBit v).val = -((u.val : ℤ) - (v.val : ℤ)) := by
  rw [flipBit_val, flipBit_val]
  ring

/-- Global bit-flip on assignments V n → Fin 2. -/
def flipAll {n : ℕ} (a : V n → Fin 2) : V n → Fin 2 :=
  fun v => flipBit (a v)

theorem flipAll_involutive {n : ℕ} (a : V n → Fin 2) : flipAll (flipAll a) = a := by
  funext v
  exact flipBit_involutive (a v)

theorem termZ_flipAll (n : ℕ) (x : Fin (n + n) → Bool) (p : Equiv.Perm (V n))
    (a : V n → Fin 2) : termZ n x p (flipAll a) = termZ n x p a := by
  unfold termZ flipAll
  have h1 : ∀ i : Fin (n + n),
      (∏ b : Bool, if x i then ((flipBit (a (i, false, b))).val : ℤ) - (flipBit (a (i, true, b))).val
                   else ((flipBit (a (i, b, false))).val : ℤ) - (flipBit (a (i, b, true))).val) =
      (∏ b : Bool, if x i then ((a (i, false, b)).val : ℤ) - (a (i, true, b)).val
                   else ((a (i, b, false)).val : ℤ) - (a (i, b, true)).val) := by
    intro i
    simp only [Fintype.prod_bool]
    split_ifs <;> simp only [flipBit_sub] <;> ring
  have h2 : ∀ i : Fin (n + n),
      (∏ b : Bool, (((flipBit (a (p (i, b, false)))).val : ℤ) - (flipBit (a (p (i, b, true)))).val)) =
      (∏ b : Bool, (((a (p (i, b, false))).val : ℤ) - (a (p (i, b, true))).val)) := by
    intro i
    simp only [Fintype.prod_bool, flipBit_sub]
    ring
  simp only [h1, h2]

/-- Every matching contraction wZ n x p is even for n ≥ 1 (splitting on the fixed vertex v₀). -/
theorem two_dvd_wZ {n : ℕ} (hn : 1 ≤ n) (x : Fin (n + n) → Bool)
    (p : Equiv.Perm (V n)) : (2 : ℤ) ∣ wZ n x p := by
  let v0 : V n := (⟨0, by omega⟩, false, false)
  let S0 : Finset (V n → Fin 2) := Finset.univ.filter (fun a => a v0 = 0)
  let S1 : Finset (V n → Fin 2) := Finset.univ.filter (fun a => a v0 = 1)
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_filter]
    intro a _ h0 h1
    rw [h0] at h1
    exact absurd h1 (by decide)
  have hunion : S0 ∪ S1 = Finset.univ := by
    ext a
    simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    generalize a v0 = u
    fin_cases u <;> simp
  have hbij : ∑ a ∈ S1, termZ n x p a = ∑ a ∈ S0, termZ n x p a := by
    refine Finset.sum_bij (fun a _ => flipAll a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      simp only [flipAll, ha, flipBit]
      rfl
    · intro a₁ _ a₂ _ h
      have := congrArg flipAll h
      simpa [flipAll_involutive] using this
    · intro b hb
      refine ⟨flipAll b, ?_, flipAll_involutive b⟩
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      simp only [flipAll, hb, flipBit]
      rfl
    · intro a _
      exact (termZ_flipAll n x p a).symm
  refine ⟨∑ a ∈ S0, termZ n x p a, ?_⟩
  unfold wZ
  rw [← hunion, Finset.sum_union hdisj, hbij, two_mul]

/-- Odd-denominator linear combinations of wQ cannot equal any odd integer (for any r, p, x, n ≥ 1). -/
theorem odd_den_ne_odd_int {n : ℕ} (hn : 1 ≤ n) (x : Fin (n + n) → Bool)
    (r : ℕ) (p : Fin r → Equiv.Perm (V n)) (c : Fin r → ℚ)
    (hden : ∀ j : Fin r, Odd (c j).den) (t : ℤ) (ht : Odd t) :
    (∑ j : Fin r, c j * wQ n x (p j)) ≠ (t : ℚ) := by
  intro heq
  let D : ℕ := ∏ j : Fin r, (c j).den
  have hD_odd : Odd D := by
    have hprod : ∀ s : Finset (Fin r), Odd (∏ j ∈ s, (c j).den) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by norm_num⟩
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        exact Odd.mul (hden a) ih
    exact hprod Finset.univ
  have hmul : (D : ℚ) * (∑ j : Fin r, c j * wQ n x (p j)) = (D : ℚ) * (t : ℚ) := by
    rw [heq]
  rw [Finset.mul_sum] at hmul
  have hterm : ∀ j : Fin r, ∃ m : ℤ,
      (D : ℚ) * (c j * wQ n x (p j)) = ((2 * m : ℤ) : ℚ) := by
    intro j
    have hdvd : (c j).den ∣ D := Finset.dvd_prod_of_mem (fun i => (c i).den) (Finset.mem_univ j)
    rcases hdvd with ⟨q, hq⟩
    rcases two_dvd_wZ hn x (p j) with ⟨k, hk⟩
    refine ⟨(q : ℤ) * (c j).num * k, ?_⟩
    have hcj : (D : ℚ) * c j = ((q : ℤ) * (c j).num : ℚ) := by
      rw [hq]
      push_cast
      have h1 : ((c j).den : ℚ) * c j = ((c j).num : ℚ) := by
        rw [mul_comm]
        exact Rat.mul_den_eq_num (c j)
      calc ((c j).den : ℚ) * (q : ℚ) * c j
          = (q : ℚ) * (((c j).den : ℚ) * c j) := by ring
        _ = (q : ℚ) * ((c j).num : ℚ) := by rw [h1]
    rw [← mul_assoc, hcj, ← wZ_cast, hk]
    push_cast
    ring
  choose m hm using hterm
  have hsum : (D : ℚ) * (t : ℚ) = ((2 * ∑ j : Fin r, m j : ℤ) : ℚ) := by
    rw [← hmul]
    simp_rw [hm]
    push_cast
    rw [Finset.mul_sum]
  have hint : (D : ℤ) * t = 2 * ∑ j : Fin r, m j := by
    exact_mod_cast hsum
  have hD_oddZ : Odd (D : ℤ) := by
    rcases hD_odd with ⟨k, hk⟩
    exact ⟨(k : ℤ), by exact_mod_cast hk⟩
  have hLHS_odd : Odd ((D : ℤ) * t) := Odd.mul hD_oddZ ht
  rcases hLHS_odd with ⟨u, hu⟩
  omega

/-- Direct specialization to pnp row 28cc8411907e: no odd-denominator rational linear combination
    of matching contractions can equal IP_n(x) at any x (for any n ≥ 1, any r). -/
theorem odd_den_ne_ip {n : ℕ} (hn : 1 ≤ n) (x : Fin (n + n) → Bool)
    (r : ℕ) (p : Fin r → Equiv.Perm (V n)) (c : Fin r → ℚ)
    (hden : ∀ j : Fin r, Odd (c j).den) :
    (∑ j : Fin r, c j * wQ n x (p j)) ≠ ipQ n x := by
  rw [← ipZ_cast]
  exact odd_den_ne_odd_int hn x r p c hden (ipZ n x) (ipZ_odd n x)

/-- Re-indexing equivalence grouping each edge (i, b, false) — (i, b, true) into a pair of bits. -/
def assignEquiv (n : ℕ) : (V n → Fin 2) ≃ (Fin (n + n) × Bool → Fin 2 × Fin 2) where
  toFun a ib := (a (ib.1, ib.2, false), a (ib.1, ib.2, true))
  invFun g v := if v.2.2 then (g (v.1, v.2.1)).2 else (g (v.1, v.2.1)).1
  left_inv a := by
    funext ⟨i, b, c⟩
    cases c <;> rfl
  right_inv g := by
    funext ⟨i, b⟩
    rfl

/-- Sharpness / break test (all n): for x = all-false and p = id, each of the 4n edges is doubled,
    giving 4n independent 2-cycles and exact contraction value wZ n all-false id = 2^(4*n). -/
theorem break_all_false_id_eval (n : ℕ) :
    wZ n (fun _ => false) (Equiv.refl (V n)) = (2 : ℤ) ^ (4 * n) := by
  unfold wZ termZ
  have hrew : ∀ a : V n → Fin 2,
      (∏ i : Fin (n + n), ∏ b : Bool,
        if (false : Bool) then ((a (i, false, b)).val : ℤ) - (a (i, true, b)).val
        else ((a (i, b, false)).val : ℤ) - (a (i, b, true)).val) *
      (∏ i : Fin (n + n), ∏ b : Bool,
        (((a ((Equiv.refl (V n)) (i, b, false))).val : ℤ) - (a ((Equiv.refl (V n)) (i, b, true))).val)) =
      ∏ ib : Fin (n + n) × Bool,
        (((assignEquiv n a ib).1.val : ℤ) - (assignEquiv n a ib).2.val) *
        (((assignEquiv n a ib).1.val : ℤ) - (assignEquiv n a ib).2.val) := by
    intro a
    simp only [Bool.false_eq_true, ↓reduceIte, Equiv.refl_apply, assignEquiv, Equiv.coe_fn_mk]
    rw [← Finset.prod_mul_distrib]
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_prod_type']
  simp_rw [hrew]
  rw [Equiv.sum_comp (assignEquiv n)
    (fun g : Fin (n + n) × Bool → Fin 2 × Fin 2 =>
      ∏ ib : Fin (n + n) × Bool,
        (((g ib).1.val : ℤ) - (g ib).2.val) * (((g ib).1.val : ℤ) - (g ib).2.val))]
  rw [← Fintype.prod_sum (fun (_ : Fin (n + n) × Bool) (u : Fin 2 × Fin 2) =>
    ((u.1.val : ℤ) - u.2.val) * ((u.1.val : ℤ) - u.2.val))]
  have hpair : (∑ u : Fin 2 × Fin 2, ((u.1.val : ℤ) - u.2.val) * ((u.1.val : ℤ) - u.2.val)) = 2 := by
    decide
  simp only [hpair, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  congr 1
  omega

/-- Even-denominator weight c = 1 / 2^(4*n) hits IP_n(all-false) = 1 for every n : ℕ. -/
theorem break_even_den_hits_ip (n : ℕ) :
    ((1 : ℚ) / (2 : ℚ) ^ (4 * n)) * wQ n (fun _ => false) (Equiv.refl (V n)) =
      ipQ n (fun _ => false) := by
  rw [← wZ_cast, break_all_false_id_eval, ← ipZ_cast]
  have hip : ipZ n (fun _ => false) = 1 := by
    unfold ipZ
    simp
  rw [hip]
  push_cast
  have hne : ((2 : ℚ) ^ (4 * n)) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hne]

end MatchingContractionParity
