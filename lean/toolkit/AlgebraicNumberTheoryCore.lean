import Mathlib

/-!
# AlgebraicNumberTheoryCore (brick 2lk, pnp/2026-12-20-1839)

DMP / PDL frame:
- COUNT: five classical integer/finite-field invariants transported across the proof:
  (1) product modulus ∏ m_i for pairwise coprime moduli on Fin k;
  (2) p-adic precision exponent k ≥ 1 lifted one p-tick at a time by Newton/Hensel;
  (3) unit-group cardinality |Fˣ| = |F| - 1 for a finite field F;
  (4) Euler half-exponent (p - 1) / 2 = p / 2 for odd primes p;
  (5) reciprocity sign exponent ((p - 1) / 2) * ((q - 1) / 2) for distinct odd primes p, q.
- WHY-LINKS:
  1. (Induction on k with Nat.chineseRemainder + Fin.prod_univ_succ gives constructive CRT
      with canonical representative x < ∏ m_i and uniqueness mod ∏ m_i) — phase yes (1.0)
  2. (First-order polynomial Taylor remainder over ℤ is divisible by h^2; coprimality of
      prime p and f'(a) yields a unique Newton lift b' = b + t*p^k mod p^{k+1}) — phase yes (1.0)
  3. (Fˣ is cyclic for any finite field F, with |Fˣ| = |F| - 1, so its generator g has
      orderOf g = |F| - 1 and hits every nonzero x via a natural power) — phase yes (1.0)
  4. (For odd prime p, (p - 1) / 2 = p / 2 and legendreSym.eq_pow gives Euler's criterion) — phase yes (1.0)
  5. (For distinct odd primes p, q, legendreSym.quadratic_reciprocity' gives Gauss QR) — phase yes (1.0)
- TICKS: Fin k induction -> poly_taylor_dvd -> Hensel k-induction -> IsCyclic.exists_generator ->
  legendreSym.eq_pow -> legendreSym.quadratic_reciprocity'.
- BREAK:
  - crt_fails_noncoprime_break: for m = ![2, 2], a = ![0, 1], no x satisfies both congruences,
    confirming pairwise coprimality is essential.
  - hensel_fails_deriv_zero_break: for p = 2, f = X^2 - 2, a = 0, 2 ∣ f(0) and 2 ∣ f'(0),
    and no b ∈ ℤ satisfies 4 ∣ b^2 - 2, confirming ¬(p ∣ f'(a)) is essential.

Matches OpenGoat pnp 120p t2 L3 row aeb272ca9b3b (Moonshot #28 B, parent 2e45c5225a30).
-/

namespace AlgebraicNumberTheoryCore

/-- First-order Taylor remainder for integer polynomials is divisible by h^2. -/
lemma poly_taylor_dvd (f : Polynomial ℤ) (x h : ℤ) :
    h ^ 2 ∣ f.eval (x + h) - f.eval x - (Polynomial.derivative f).eval x * h := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, Polynomial.derivative_add]
    have hsum : (p.eval (x + h) + q.eval (x + h)) - (p.eval x + q.eval x) -
        ((Polynomial.derivative p).eval x + (Polynomial.derivative q).eval x) * h =
        (p.eval (x + h) - p.eval x - (Polynomial.derivative p).eval x * h) +
        (q.eval (x + h) - q.eval x - (Polynomial.derivative q).eval x * h) := by ring
    rw [hsum]
    exact dvd_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
    have hpow : h ^ 2 ∣ (x + h) ^ n - x ^ n - (n : ℤ) * x ^ (n - 1) * h := by
      induction n with
      | zero => simp
      | succ m ih =>
        cases m with
        | zero =>
          simp only [Nat.zero_add, pow_one, Nat.cast_one, Nat.sub_self, pow_zero]
          have : x + h - x - 1 * 1 * h = 0 := by ring
          rw [this]
          exact dvd_zero _
        | succ r =>
          obtain ⟨q, hq⟩ := ih
          have hstep : (x + h) ^ (r + 2) - x ^ (r + 2) - ((r + 2 : ℕ) : ℤ) * x ^ (r + 1) * h =
              h ^ 2 * (q * (x + h) + ((r + 1 : ℕ) : ℤ) * x ^ r) := by
            have h1 : (x + h) ^ (r + 1) =
                x ^ (r + 1) + ((r + 1 : ℕ) : ℤ) * x ^ r * h + h ^ 2 * q := by
              have hq' : (x + h) ^ (r + 1) - x ^ (r + 1) - ((r + 1 : ℕ) : ℤ) * x ^ r * h =
                  h ^ 2 * q := hq
              linarith
            calc (x + h) ^ (r + 2) - x ^ (r + 2) - ((r + 2 : ℕ) : ℤ) * x ^ (r + 1) * h
                = (x + h) ^ (r + 1) * (x + h) - x ^ (r + 2) -
                    ((r + 2 : ℕ) : ℤ) * x ^ (r + 1) * h := by rw [pow_succ]
              _ = (x ^ (r + 1) + ((r + 1 : ℕ) : ℤ) * x ^ r * h + h ^ 2 * q) * (x + h) -
                    x ^ (r + 2) - ((r + 2 : ℕ) : ℤ) * x ^ (r + 1) * h := by rw [h1]
              _ = h ^ 2 * (q * (x + h) + ((r + 1 : ℕ) : ℤ) * x ^ r) := by
                    push_cast; rw [pow_succ x (r + 1), pow_succ x r]; ring
          exact ⟨q * (x + h) + ((r + 1 : ℕ) : ℤ) * x ^ r, hstep⟩
    obtain ⟨q, hq⟩ := hpow
    refine ⟨c * q, ?_⟩
    calc c * (x + h) ^ n - c * x ^ n - c * (n : ℤ) * x ^ (n - 1) * h
        = c * ((x + h) ^ n - x ^ n - (n : ℤ) * x ^ (n - 1) * h) := by ring
      _ = c * (h ^ 2 * q) := by rw [hq]
      _ = h ^ 2 * (c * q) := by ring

/-- (1) Constructive multi-modulus Chinese Remainder Theorem over Fin k with uniqueness. -/
theorem crt_fin :
    ∀ (k : ℕ) (m a : Fin k → ℕ),
      (∀ i : Fin k, 0 < m i) →
      (∀ i j : Fin k, i ≠ j → Nat.Coprime (m i) (m j)) →
      ∃ x : ℕ, x < ∏ i : Fin k, m i ∧
        (∀ i : Fin k, Nat.ModEq (m i) x (a i)) ∧
        (∀ y : ℕ, (∀ i : Fin k, Nat.ModEq (m i) y (a i)) →
          Nat.ModEq (∏ i : Fin k, m i) y x) := by
  intro k
  induction k with
  | zero =>
    intro m a _ _
    refine ⟨0, by simp, fun i => Fin.elim0 i, fun y _ => by simpa using Nat.modEq_one⟩
  | succ k ih =>
    intro m a hpos hcop
    obtain ⟨x', hx'lt, hx'mod, hx'uniq⟩ := ih (fun i => m i.succ) (fun i => a i.succ)
      (fun i => hpos i.succ)
      (fun i j hij => hcop i.succ j.succ (fun h => hij (Fin.succ_injective _ h)))
    set M' : ℕ := ∏ i : Fin k, m i.succ
    have hM'pos : 0 < M' := Finset.prod_pos (fun i _ => hpos i.succ)
    have hcop0 : Nat.Coprime (m 0) M' :=
      Nat.Coprime.prod_right (fun i _ => hcop 0 i.succ (Fin.succ_ne_zero i).symm)
    let cr := Nat.chineseRemainder hcop0 (a 0) x'
    let M : ℕ := m 0 * M'
    have hM : ∏ i : Fin (k + 1), m i = M := Fin.prod_univ_succ m
    have hMpos : 0 < M := Nat.mul_pos (hpos 0) hM'pos
    refine ⟨cr.val % M, ?_, ?_, ?_⟩
    · rw [hM]; exact Nat.mod_lt _ hMpos
    · intro i
      refine Fin.cases ?_ ?_ i
      · have h1 : Nat.ModEq (m 0) (cr.val % M) cr.val :=
          (Nat.mod_modEq cr.val M).of_dvd (dvd_mul_right (m 0) M')
        exact h1.trans cr.property.1
      · intro j
        have h1 : Nat.ModEq M' (cr.val % M) cr.val :=
          (Nat.mod_modEq cr.val M).of_dvd (dvd_mul_left M' (m 0))
        have h2 : Nat.ModEq M' (cr.val % M) x' := h1.trans cr.property.2
        have hdvd : m j.succ ∣ M' := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
        exact (h2.of_dvd hdvd).trans (hx'mod j)
    · intro y hy
      rw [hM]
      have hy0 : Nat.ModEq (m 0) y (cr.val % M) := by
        have h1 : Nat.ModEq (m 0) (cr.val % M) cr.val :=
          (Nat.mod_modEq cr.val M).of_dvd (dvd_mul_right (m 0) M')
        exact (hy 0).trans (cr.property.1.symm.trans h1.symm)
      have hy' : Nat.ModEq M' y (cr.val % M) := by
        have h1 : Nat.ModEq M' (cr.val % M) cr.val :=
          (Nat.mod_modEq cr.val M).of_dvd (dvd_mul_left M' (m 0))
        have hyx' : Nat.ModEq M' y x' := hx'uniq y (fun j => hy j.succ)
        exact hyx'.trans (cr.property.2.symm.trans h1.symm)
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop0).mp ⟨hy0, hy'⟩

/-- (2) Hensel's Lemma for exact polynomial root lifting mod p^k (existence & uniqueness). -/
theorem hensel_lift :
    ∀ (p : ℕ) (f : Polynomial ℤ) (a : ℤ),
      Nat.Prime p →
      (p : ℤ) ∣ f.eval a →
      ¬ ((p : ℤ) ∣ (Polynomial.derivative f).eval a) →
      ∀ k : ℕ, 1 ≤ k →
        ∃ b : ℤ, (p : ℤ) ^ k ∣ f.eval b ∧ (p : ℤ) ∣ (b - a) ∧
          ∀ c : ℤ, (p : ℤ) ^ k ∣ f.eval c → (p : ℤ) ∣ (c - a) → (p : ℤ) ^ k ∣ (c - b) := by
  intro p f a hp hfa hf'a k hk
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hmain : ∀ m : ℕ, ∃ b : ℤ,
      (p : ℤ) ^ (m + 1) ∣ f.eval b ∧ (p : ℤ) ∣ (b - a) ∧
      ∀ c : ℤ, (p : ℤ) ^ (m + 1) ∣ f.eval c → (p : ℤ) ∣ (c - a) →
        (p : ℤ) ^ (m + 1) ∣ (c - b) := by
    intro m
    induction m with
    | zero =>
      refine ⟨a, by simpa using hfa, by simp, fun c _ hca => by simpa using hca⟩
    | succ m ih =>
      obtain ⟨b, hfb, hba, huniq⟩ := ih
      set k' : ℕ := m + 1
      have hf'b : ¬ ((p : ℤ) ∣ (Polynomial.derivative f).eval b) := by
        intro hdiv
        have hsub : (p : ℤ) ∣ (Polynomial.derivative f).eval b - (Polynomial.derivative f).eval a :=
          dvd_trans hba (Polynomial.sub_dvd_eval_sub b a (Polynomial.derivative f))
        have : (p : ℤ) ∣ (Polynomial.derivative f).eval a := by
          have heq : (Polynomial.derivative f).eval a =
              (Polynomial.derivative f).eval b -
              ((Polynomial.derivative f).eval b - (Polynomial.derivative f).eval a) := by ring
          rw [heq]
          exact dvd_sub hdiv hsub
        exact hf'a this
      have hcop : IsCoprime (p : ℤ) ((Polynomial.derivative f).eval b) :=
        hpZ.coprime_iff_not_dvd.mpr hf'b
      obtain ⟨u, v, huv⟩ := hcop
      obtain ⟨q, hq⟩ := hfb
      let t : ℤ := -v * q
      let b' : ℤ := b + t * (p : ℤ) ^ k'
      have h2k : k' + 1 ≤ 2 * k' := by omega
      have hp2dvd : (p : ℤ) ^ (k' + 1) ∣ (t * (p : ℤ) ^ k') ^ 2 := by
        have h1 : (t * (p : ℤ) ^ k') ^ 2 = (p : ℤ) ^ (2 * k') * t ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm k' 2]; ring
        rw [h1]
        exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) h2k) (t ^ 2)
      have hfb' : (p : ℤ) ^ (k' + 1) ∣ f.eval b' := by
        have htay := dvd_trans hp2dvd (poly_taylor_dvd f b (t * (p : ℤ) ^ k'))
        have hlin : (p : ℤ) ^ (k' + 1) ∣
            f.eval b + (Polynomial.derivative f).eval b * (t * (p : ℤ) ^ k') := by
          refine ⟨q * u, ?_⟩
          have h1 : f.eval b + (Polynomial.derivative f).eval b * (t * (p : ℤ) ^ k') =
              (p : ℤ) ^ k' * q * (1 - v * (Polynomial.derivative f).eval b) := by
            rw [hq]; dsimp [t]; ring
          have h2 : 1 - v * (Polynomial.derivative f).eval b = u * (p : ℤ) := by linarith
          rw [h1, h2, pow_succ]; ring
        have hdecomp : f.eval b' =
            (f.eval b' - f.eval b - (Polynomial.derivative f).eval b * (t * (p : ℤ) ^ k')) +
            (f.eval b + (Polynomial.derivative f).eval b * (t * (p : ℤ) ^ k')) := by ring
        rw [hdecomp]
        exact dvd_add htay hlin
      have hb'a : (p : ℤ) ∣ (b' - a) := by
        have h1 : b' - a = (b - a) + (p : ℤ) ^ k' * t := by dsimp [b']; ring
        rw [h1]
        exact dvd_add hba (dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by omega)) t)
      refine ⟨b', hfb', hb'a, ?_⟩
      intro c hfc hca
      have hfc_prev : (p : ℤ) ^ k' ∣ f.eval c :=
        dvd_trans (pow_dvd_pow (p : ℤ) (Nat.le_succ k')) hfc
      obtain ⟨s, hs⟩ := huniq c hfc_prev hca
      have hc_eq : c = b + s * (p : ℤ) ^ k' := by linarith
      have hp2s : (p : ℤ) ^ (k' + 1) ∣ (s * (p : ℤ) ^ k') ^ 2 := by
        have h1 : (s * (p : ℤ) ^ k') ^ 2 = (p : ℤ) ^ (2 * k') * s ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm k' 2]; ring
        rw [h1]
        exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) h2k) (s ^ 2)
      have htay_c := dvd_trans hp2s (poly_taylor_dvd f b (s * (p : ℤ) ^ k'))
      have htay_b' := dvd_trans hp2dvd (poly_taylor_dvd f b (t * (p : ℤ) ^ k'))
      rw [← hc_eq] at htay_c
      have hdiff : (p : ℤ) ^ (k' + 1) ∣
          (Polynomial.derivative f).eval b * (s - t) * (p : ℤ) ^ k' := by
        have heq : (Polynomial.derivative f).eval b * (s - t) * (p : ℤ) ^ k' =
            (f.eval c - f.eval b') -
            ((f.eval c - f.eval b - (Polynomial.derivative f).eval b * (s * (p : ℤ) ^ k')) -
             (f.eval b' - f.eval b - (Polynomial.derivative f).eval b * (t * (p : ℤ) ^ k'))) := by
          dsimp [b']; ring
        rw [heq]
        exact dvd_sub (dvd_sub hfc hfb') (dvd_sub htay_c htay_b')
      have hp_dvd : (p : ℤ) ∣ (Polynomial.derivative f).eval b * (s - t) := by
        obtain ⟨w, hw⟩ := hdiff
        refine ⟨w, ?_⟩
        have hpk_ne : (p : ℤ) ^ k' ≠ 0 := pow_ne_zero k' (Nat.cast_ne_zero.mpr hp.ne_zero)
        apply mul_right_cancel₀ hpk_ne
        calc (Polynomial.derivative f).eval b * (s - t) * (p : ℤ) ^ k'
            = (p : ℤ) ^ (k' + 1) * w := hw
          _ = (p : ℤ) * w * (p : ℤ) ^ k' := by rw [pow_succ]; ring
      have hp_st : (p : ℤ) ∣ (s - t) := (hpZ.dvd_mul.mp hp_dvd).resolve_left hf'b
      obtain ⟨r, hr⟩ := hp_st
      refine ⟨r, ?_⟩
      calc c - b' = (s - t) * (p : ℤ) ^ k' := by rw [hc_eq]; dsimp [b']; ring
        _ = ((p : ℤ) * r) * (p : ℤ) ^ k' := by rw [hr]
        _ = (p : ℤ) ^ (k' + 1) * r := by rw [pow_succ]; ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact hmain m

/-- (3) Finite-field multiplicative group cyclicity with explicit generator order. -/
theorem finite_field_units_cyclic :
    ∀ (F : Type) [Field F] [Fintype F],
      ∃ g : Fˣ, orderOf g = Fintype.card F - 1 ∧
        ∀ x : F, x ≠ 0 → ∃ n : ℕ, (g : F) ^ n = x := by
  intro F _ _
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  refine ⟨g, ?_, ?_⟩
  · rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  · intro x hx
    have hmem : Units.mk0 x hx ∈ Subgroup.zpowers g := hg (Units.mk0 x hx)
    rw [← mem_powers_iff_mem_zpowers] at hmem
    obtain ⟨n, hn⟩ := hmem
    refine ⟨n, ?_⟩
    have := congrArg (fun u : Fˣ => (u : F)) hn
    simpa using this

/-- (4) Euler's criterion for the Legendre symbol at odd primes. -/
theorem euler_criterion :
    ∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 2 → ∀ a : ℤ,
      (a : ZMod p) ^ ((p - 1) / 2) = (legendreSym p a : ZMod p) := by
  intro p hp hp2 a
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  have hexp : (p - 1) / 2 = p / 2 := by
    obtain ⟨k, rfl⟩ := hodd
    omega
  rw [hexp, ← legendreSym.eq_pow p a]

/-- (5) Gauss Quadratic Reciprocity for distinct odd primes. -/
theorem gauss_quadratic_reciprocity :
    ∀ (p q : ℕ) [Fact (Nat.Prime p)] [Fact (Nat.Prime q)],
      p ≠ 2 → q ≠ 2 → p ≠ q →
      legendreSym p q * legendreSym q p = (-1 : ℤ) ^ (((p - 1) / 2) * ((q - 1) / 2)) := by
  intro p q hp hq hp2 hq2 hpq
  have hp_odd : Odd p := hp.out.odd_of_ne_two hp2
  have hq_odd : Odd q := hq.out.odd_of_ne_two hq2
  have hp_half : (p - 1) / 2 = p / 2 := by obtain ⟨k, rfl⟩ := hp_odd; omega
  have hq_half : (q - 1) / 2 = q / 2 := by obtain ⟨k, rfl⟩ := hq_odd; omega
  rw [hp_half, hq_half]
  have hqr := legendreSym.quadratic_reciprocity' hp2 hq2
  have hne : ((q : ℤ) : ZMod p) ≠ 0 := by
    intro hzero
    have hdvd : (p : ℤ) ∣ (q : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (q : ℤ) p).mp hzero
    have hnat : p ∣ q := Int.natCast_dvd_natCast.mp hdvd
    rcases (Nat.dvd_prime hq.out).mp hnat with h1 | h2
    · exact hp.out.ne_one h1
    · exact hpq h2
  have hsq : legendreSym p q * legendreSym p q = 1 := by
    rcases legendreSym.eq_one_or_neg_one p hne with h | h <;> simp [h]
  calc legendreSym p q * legendreSym q p
      = (-1 : ℤ) ^ (p / 2 * (q / 2)) * (legendreSym p q * legendreSym p q) := by
          rw [hqr]; ring
    _ = (-1 : ℤ) ^ (p / 2 * (q / 2)) := by rw [hsq, mul_one]

/-- Exact statement of OpenGoat pnp 120p t2 L3 row aeb272ca9b3b (Moonshot #28 B). -/
theorem aeb272ca9b3b_moonshot28b :
    (
      (∀ (k : ℕ) (m a : Fin k → ℕ),
        (∀ i : Fin k, 0 < m i) →
        (∀ i j : Fin k, i ≠ j → Nat.Coprime (m i) (m j)) →
        ∃ x : ℕ, x < ∏ i : Fin k, m i ∧
          (∀ i : Fin k, Nat.ModEq (m i) x (a i)) ∧
          (∀ y : ℕ, (∀ i : Fin k, Nat.ModEq (m i) y (a i)) →
            Nat.ModEq (∏ i : Fin k, m i) y x)) ∧
      (∀ (p : ℕ) (f : Polynomial ℤ) (a : ℤ),
        Nat.Prime p →
        (p : ℤ) ∣ f.eval a →
        ¬ ((p : ℤ) ∣ (Polynomial.derivative f).eval a) →
        ∀ k : ℕ, 1 ≤ k →
          ∃ b : ℤ, (p : ℤ) ^ k ∣ f.eval b ∧ (p : ℤ) ∣ (b - a) ∧
            ∀ c : ℤ, (p : ℤ) ^ k ∣ f.eval c → (p : ℤ) ∣ (c - a) → (p : ℤ) ^ k ∣ (c - b)) ∧
      (∀ (F : Type) [Field F] [Fintype F],
        ∃ g : Fˣ, orderOf g = Fintype.card F - 1 ∧
          ∀ x : F, x ≠ 0 → ∃ n : ℕ, (g : F) ^ n = x) ∧
      (∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 2 → ∀ a : ℤ,
        (a : ZMod p) ^ ((p - 1) / 2) = (legendreSym p a : ZMod p)) ∧
      (∀ (p q : ℕ) [Fact (Nat.Prime p)] [Fact (Nat.Prime q)],
        p ≠ 2 → q ≠ 2 → p ≠ q →
        legendreSym p q * legendreSym q p = (-1 : ℤ) ^ (((p - 1) / 2) * ((q - 1) / 2)))
    ) :=
  ⟨crt_fin, hensel_lift, finite_field_units_cyclic, euler_criterion, gauss_quadratic_reciprocity⟩

/-- Break test 1: CRT fails without pairwise coprimality (m = ![2, 2], a = ![0, 1]). -/
theorem crt_fails_noncoprime_break :
    ¬ ∃ x : ℕ, Nat.ModEq 2 x 0 ∧ Nat.ModEq 2 x 1 := by
  rintro ⟨x, h0, h1⟩
  have h01 : Nat.ModEq 2 0 1 := h0.symm.trans h1
  norm_num [Nat.ModEq] at h01

/-- Break test 2: Hensel lifting fails when p ∣ f'(a) (p = 2, f = X^2 - 2, a = 0, k = 2). -/
theorem hensel_fails_deriv_zero_break :
    ¬ ∃ b : ℤ, (2 : ℤ) ^ 2 ∣ (b ^ 2 - 2) := by
  rintro ⟨b, ⟨q, hq⟩⟩
  have hmod : (b ^ 2 - 2) % 4 = 0 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rw [sq] at hmod
  have h2 : (b * b) % 4 = (b % 4) * (b % 4) % 4 := Int.mul_emod b b 4
  rcases hb with h | h | h | h <;> (rw [h] at h2; omega)

end AlgebraicNumberTheoryCore
