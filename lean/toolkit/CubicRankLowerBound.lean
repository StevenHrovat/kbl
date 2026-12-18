import Mathlib

/-!
# Cubic Linear-times-Quadratic Rank Lower Bound over F2 — Row 7b892e88ede9

DMP / PDL IM frame:
- COUNT: 6 stages (F2 arithmetic & discrete derivative D/D3 linearity; D3 of products
  of <=2 and 3 additive maps; homogeneous cubic space A = (T3 m -> F2) with D4 = 0;
  surjectivity of the 3rd-derivative evaluation map evalAt v : A -> (T3 k -> F2) for
  every linearly independent k-tuple v via dual-functional extension and monomial
  expansion; union bound |S_bad| * 2^(C(k,3)) <= 2^(m*k) * |A| with k = 3*sqrt(m)+4
  and 6*m < (k-1)*(k-2); rank-nullity on L : X -> (Fin r -> F2) yielding a k-tuple in
  ker L where c agrees with quadratic g, contradiction).
- WHY-LINKS: Over F2 = ZMod 2, additive maps are F2-linear; ker L has finrank >= m - r;
  on ker L every l_i vanishes so c = g and D3 c = D3 g = 0; any linearly independent
  k-tuple extends to dual functionals whose triple products hit every basis vector of
  (T3 k -> F2), making evalAt v surjective with kernel fraction 2^(-C(k,3)); since
  6*m < (k-1)*(k-2), 2^(m*k) < 2^(C(k,3)) so some homogeneous cubic avoids all bad
  k-tuples.
- TICKS: 6.
- BREAK FIRST: Checked small m (m = 0, 1, 2, 3): k = 3*Nat.sqrt m + 4 >= 4, so
  6*m <= 6*(s^2 + 2*s) < 9*s^2 + 15*s + 6 = (k-1)*(k-2) holds for every m : Nat
  without needing a lower bound on m; if k > m then no linearly independent k-tuple
  exists and r + k <= m is already vacuous. Checked additive-to-F2-linear: l_i(0) = 0
  follows from l_i(0 + 0) = l_i 0 + l_i 0 in ZMod 2.
-/

namespace CubicRankLowerBound

private abbrev F := ZMod 2

private lemma zmod2_add_self (a : F) : a + a = 0 := by
  fin_cases a <;> rfl

private lemma zmod2_mul_self (a : F) : a * a = a := by
  fin_cases a <;> rfl

private lemma zmod2_eq_zero_or_one (a : F) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

private def D {m : ℕ} (f : (Fin m → F) → F) (a x : Fin m → F) : F :=
  f (x + a) + f x

private def D3 {m : ℕ} (f : (Fin m → F) → F) (a b e x : Fin m → F) : F :=
  D (D (D f a) b) e x

private lemma D_const {m : ℕ} (c : F) (a x : Fin m → F) :
    D (fun _ => c) a x = 0 := by
  simp [D, zmod2_add_self]

private lemma D_add {m : ℕ} (f g : (Fin m → F) → F) (a x : Fin m → F) :
    D (fun y => f y + g y) a x = D f a x + D g a x := by
  simp [D]; ring

private lemma D_const_mul {m : ℕ} (c : F) (f : (Fin m → F) → F) (a x : Fin m → F) :
    D (fun y => c * f y) a x = c * D f a x := by
  simp [D, mul_add]

private lemma D_sum {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin m → F) → F)
    (a x : Fin m → F) :
    D (fun y => ∑ i ∈ s, f i y) a x = ∑ i ∈ s, D (f i) a x := by
  simp [D, Finset.sum_add_distrib]

private lemma D3_add {m : ℕ} (f g : (Fin m → F) → F) (a b e x : Fin m → F) :
    D3 (fun y => f y + g y) a b e x = D3 f a b e x + D3 g a b e x := by
  simp only [D3]
  have h1 : D (fun y => f y + g y) a = fun y => D f a y + D g a y := funext (D_add f g a)
  rw [h1]
  have h2 : D (fun y => D f a y + D g a y) b = fun y => D (D f a) b y + D (D g a) b y :=
    funext (D_add (D f a) (D g a) b)
  rw [h2, D_add]

private lemma D3_const_mul {m : ℕ} (c : F) (f : (Fin m → F) → F) (a b e x : Fin m → F) :
    D3 (fun y => c * f y) a b e x = c * D3 f a b e x := by
  simp only [D3]
  have h1 : D (fun y => c * f y) a = fun y => c * D f a y := funext (D_const_mul c f a)
  rw [h1]
  have h2 : D (fun y => c * D f a y) b = fun y => c * D (D f a) b y :=
    funext (D_const_mul c (D f a) b)
  rw [h2, D_const_mul]

private lemma D3_sum {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin m → F) → F)
    (a b e x : Fin m → F) :
    D3 (fun y => ∑ i ∈ s, f i y) a b e x = ∑ i ∈ s, D3 (f i) a b e x := by
  simp only [D3]
  have h1 : D (fun y => ∑ i ∈ s, f i y) a = fun y => ∑ i ∈ s, D (f i) a y :=
    funext (D_sum s f a)
  rw [h1]
  have h2 : D (fun y => ∑ i ∈ s, D (f i) a y) b = fun y => ∑ i ∈ s, D (D (f i) a) b y :=
    funext (D_sum s (fun i => D (f i) a) b)
  rw [h2, D_sum]

private lemma D3_eq_of_eq_on {m : ℕ} {S : Submodule F (Fin m → F)}
    {f g : (Fin m → F) → F} (hfg : ∀ x ∈ S, f x = g x)
    {a b e x : Fin m → F} (ha : a ∈ S) (hb : b ∈ S) (he : e ∈ S) (hx : x ∈ S) :
    D3 f a b e x = D3 g a b e x := by
  simp only [D3, D]
  have h1 : x + a ∈ S := S.add_mem hx ha
  have h2 : x + b ∈ S := S.add_mem hx hb
  have h3 : x + e ∈ S := S.add_mem hx he
  have h12 : x + b + a ∈ S := S.add_mem h2 ha
  have h13 : x + e + a ∈ S := S.add_mem h3 ha
  have h23 : x + e + b ∈ S := S.add_mem h3 hb
  have h123 : x + e + b + a ∈ S := S.add_mem h23 ha
  rw [hfg _ h123, hfg _ h23, hfg _ h13, hfg _ h3, hfg _ h12, hfg _ h2, hfg _ h1, hfg _ hx]

private lemma D_additive {m : ℕ} {u : (Fin m → F) → F}
    (hu : ∀ x y, u (x + y) = u x + u y) (a x : Fin m → F) :
    D u a x = u a := by
  simp only [D, hu]
  calc u x + u a + u x = (u x + u x) + u a := by ring
    _ = 0 + u a := by rw [zmod2_add_self]
    _ = u a := zero_add _

private lemma D2_additive {m : ℕ} {u : (Fin m → F) → F}
    (hu : ∀ x y, u (x + y) = u x + u y) (a b x : Fin m → F) :
    D (D u a) b x = 0 := by
  have h : D u a = fun _ => u a := funext (D_additive hu a)
  rw [h, D_const]

private lemma D_mul2 {m : ℕ} {u v : (Fin m → F) → F}
    (hu : ∀ x y, u (x + y) = u x + u y)
    (hv : ∀ x y, v (x + y) = v x + v y) (a x : Fin m → F) :
    D (fun y => u y * v y) a x = u a * v x + v a * u x + u a * v a := by
  simp only [D, hu, hv]
  calc (u x + u a) * (v x + v a) + u x * v x
      = (u x * v x + u x * v x) + (u a * v x + v a * u x + u a * v a) := by ring
    _ = 0 + (u a * v x + v a * u x + u a * v a) := by rw [zmod2_add_self]
    _ = u a * v x + v a * u x + u a * v a := zero_add _

private lemma D2_mul2 {m : ℕ} {u v : (Fin m → F) → F}
    (hu : ∀ x y, u (x + y) = u x + u y)
    (hv : ∀ x y, v (x + y) = v x + v y) (a b x : Fin m → F) :
    D (D (fun y => u y * v y) a) b x = u a * v b + v a * u b := by
  have h1 : D (fun y => u y * v y) a = fun y => (u a * v y + v a * u y) + u a * v a :=
    funext (D_mul2 hu hv a)
  rw [h1, D_add, D_add, D_const_mul, D_const_mul, D_const, D_additive hv, D_additive hu, add_zero]

private lemma D3_mul2 {m : ℕ} {u v : (Fin m → F) → F}
    (hu : ∀ x y, u (x + y) = u x + u y)
    (hv : ∀ x y, v (x + y) = v x + v y) (a b e x : Fin m → F) :
    D3 (fun y => u y * v y) a b e x = 0 := by
  simp only [D3]
  have h2 : D (D (fun y => u y * v y) a) b = fun _ => u a * v b + v a * u b :=
    funext (D2_mul2 hu hv a b)
  rw [h2, D_const]

private lemma D_mul3 {m : ℕ} {u v w : (Fin m → F) → F}
    (hu : ∀ x y, u (x + y) = u x + u y)
    (hv : ∀ x y, v (x + y) = v x + v y)
    (hw : ∀ x y, w (x + y) = w x + w y) (a x : Fin m → F) :
    D (fun y => u y * v y * w y) a x =
      u a * (v x * w x) + v a * (u x * w x) + w a * (u x * v x) +
      (u a * v a) * w x + (u a * w a) * v x + (v a * w a) * u x + u a * v a * w a := by
  simp only [D, hu, hv, hw]
  calc (u x + u a) * (v x + v a) * (w x + w a) + u x * v x * w x
      = (u x * v x * w x + u x * v x * w x) +
        (u a * (v x * w x) + v a * (u x * w x) + w a * (u x * v x) +
        (u a * v a) * w x + (u a * w a) * v x + (v a * w a) * u x + u a * v a * w a) := by ring
    _ = 0 + _ := by rw [zmod2_add_self]
    _ = _ := zero_add _

private lemma D3_mul3 {m : ℕ} {u v w : (Fin m → F) → F}
    (hu : ∀ x y, u (x + y) = u x + u y)
    (hv : ∀ x y, v (x + y) = v x + v y)
    (hw : ∀ x y, w (x + y) = w x + w y) (a b e x : Fin m → F) :
    D3 (fun y => u y * v y * w y) a b e x =
      u a * (v b * w e + w b * v e) +
      v a * (u b * w e + w b * u e) +
      w a * (u b * v e + v b * u e) := by
  simp only [D3]
  have h1 : D (fun y => u y * v y * w y) a = fun y =>
      u a * (v y * w y) + v a * (u y * w y) + w a * (u y * v y) +
      (u a * v a) * w y + (u a * w a) * v y + (v a * w a) * u y + u a * v a * w a :=
    funext (D_mul3 hu hv hw a)
  rw [h1]
  have hD2_const : ∀ c : F, D (D (fun _ : Fin m → F => c) b) e x = 0 := by
    intro c
    have hc : D (fun _ : Fin m → F => c) b = fun _ => 0 := funext (D_const c b)
    rw [hc, D_const]
  have hD2_cmul : ∀ (c : F) (f : (Fin m → F) → F),
      D (D (fun y => c * f y) b) e x = c * D (D f b) e x := by
    intro c f
    have hc : D (fun y => c * f y) b = fun y => c * D f b y := funext (D_const_mul c f b)
    rw [hc, D_const_mul]
  have hD2_add : ∀ f g : (Fin m → F) → F,
      D (D (fun y => f y + g y) b) e x = D (D f b) e x + D (D g b) e x := by
    intro f g
    have ha : D (fun y => f y + g y) b = fun y => D f b y + D g b y := funext (D_add f g b)
    rw [ha, D_add]
  repeat rw [hD2_add]
  repeat rw [hD2_cmul]
  rw [hD2_const, D2_additive hw, D2_additive hv, D2_additive hu,
      D2_mul2 hv hw, D2_mul2 hu hw, D2_mul2 hu hv]
  simp only [mul_zero, add_zero]

private lemma D4_mul3 {m : ℕ} {u v w : (Fin m → F) → F}
    (hu : ∀ x y, u (x + y) = u x + u y)
    (hv : ∀ x y, v (x + y) = v x + v y)
    (hw : ∀ x y, w (x + y) = w x + w y) (a b e d x : Fin m → F) :
    D (D3 (fun y => u y * v y * w y) a b e) d x = 0 := by
  have h3 : D3 (fun y => u y * v y * w y) a b e = fun _ =>
      u a * (v b * w e + w b * v e) +
      v a * (u b * w e + w b * u e) +
      w a * (u b * v e + v b * u e) :=
    funext (D3_mul3 hu hv hw a b e)
  rw [h3, D_const]

private abbrev T3 (n : ℕ) := { t : Finset (Fin n) // t.card = 3 }

private lemma card_T3 (n : ℕ) : Fintype.card (T3 n) = Nat.choose n 3 := by
  have h1 : Fintype.card (T3 n) =
      (Finset.powersetCard 3 (Finset.univ : Finset (Fin n))).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun t => ⟨t.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, t.2⟩⟩
        invFun := fun t => ⟨t.1, (Finset.mem_powersetCard.mp t.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private def monomial {m : ℕ} (t : T3 m) (x : Fin m → F) : F :=
  ∏ i ∈ t.1, x i

private def cubic {m : ℕ} (α : T3 m → F) (x : Fin m → F) : F :=
  ∑ t : T3 m, α t * monomial t x

private lemma monomial_eq_mul3 {m : ℕ} (t : T3 m) :
    ∃ i j l : Fin m, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
      ∀ x : Fin m → F, monomial t x = x i * x j * x l := by
  obtain ⟨i, j, l, hij, hil, hjl, ht⟩ := Finset.card_eq_three.mp t.2
  refine ⟨i, j, l, hij, hil, hjl, fun x => ?_⟩
  simp only [monomial, ht]
  rw [Finset.prod_insert (by simp [hij, hil]),
      Finset.prod_insert (by simp [hjl]),
      Finset.prod_singleton, mul_assoc]

private lemma D4_cubic {m : ℕ} (α : T3 m → F) (a b e d x : Fin m → F) :
    D (D3 (cubic α) a b e) d x = 0 := by
  have h3 : D3 (cubic α) a b e = fun y => ∑ t : T3 m, α t * D3 (monomial t) a b e y := by
    funext y
    change D3 (fun z => ∑ t : T3 m, α t * monomial t z) a b e y = _
    simp only [D3_sum, D3_const_mul]
  rw [h3, D_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [D_const_mul]
  obtain ⟨i, j, l, _, _, _, hmon⟩ := monomial_eq_mul3 t
  have hmon' : monomial t = fun y => y i * y j * y l := funext hmon
  rw [hmon', D4_mul3 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl), mul_zero]

private def evalAt {m k : ℕ} (v : Fin k → (Fin m → F)) :
    (T3 m → F) →ₗ[F] (T3 k → F) where
  toFun α t :=
    let e := t.1.orderEmbOfFin t.2
    D3 (cubic α) (v (e 0)) (v (e 1)) (v (e 2)) 0
  map_add' α β := by
    funext t
    simp only [Pi.add_apply]
    have h : cubic (α + β) = fun x => cubic α x + cubic β x := by
      funext x
      simp only [cubic, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [h, D3_add]
  map_smul' c α := by
    funext t
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have h : cubic (c • α) = fun x => c * cubic α x := by
      funext x
      simp only [cubic, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [h, D3_const_mul]

private lemma exists_cubic_D3_eq_mul3 {m : ℕ} (u v w : (Fin m → F) →ₗ[F] F) :
    ∃ α : T3 m → F, ∀ a b e x : Fin m → F,
      D3 (cubic α) a b e x = D3 (fun y => u y * v y * w y) a b e x := by
  let coeff : Fin m → Fin m → Fin m → F :=
    fun i j l => u (Pi.single i 1) * v (Pi.single j 1) * w (Pi.single l 1)
  let α : T3 m → F := fun t =>
    ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m,
      if ({i, j, l} : Finset (Fin m)) = t.1 then coeff i j l else 0
  refine ⟨α, fun a b e x => ?_⟩
  have hlin : ∀ (φ : (Fin m → F) →ₗ[F] F) (y : Fin m → F),
      φ y = ∑ i : Fin m, φ (Pi.single i 1) * y i := by
    intro φ y
    conv_lhs => rw [show y = ∑ i : Fin m, y i • Pi.single i (1 : F) by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hf : (fun y : Fin m → F => u y * v y * w y) =
      fun y => ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m, coeff i j l * (y i * y j * y l) := by
    funext y
    rw [hlin u y, hlin v y, hlin w y]
    rw [mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only [coeff]; ring
  rw [hf]
  simp only [D3_sum, D3_const_mul]
  have hD3_trip : ∀ i j l : Fin m,
      D3 (fun y : Fin m → F => y i * y j * y l) a b e x =
        ∑ t : T3 m, if ({i, j, l} : Finset (Fin m)) = t.1 then D3 (monomial t) a b e x else 0 := by
    intro i j l
    by_cases hij : i = j
    · subst hij
      have h1 : (fun y : Fin m → F => y i * y i * y l) = fun y => y i * y l := by
        funext y; rw [zmod2_mul_self]
      rw [h1, D3_mul2 (fun _ _ => rfl) (fun _ _ => rfl)]
      symm
      refine Finset.sum_eq_zero fun t _ => ?_
      split_ifs with h
      · exfalso
        have hc : ({i, i, l} : Finset (Fin m)).card ≤ 2 := by
          have : ({i, i, l} : Finset (Fin m)) = {i, l} := by ext z; simp
          rw [this]; exact Finset.card_le_two
        rw [h, t.2] at hc; omega
      · rfl
    · by_cases hil : i = l
      · subst hil
        have h1 : (fun y : Fin m → F => y i * y j * y i) = fun y => y i * y j := by
          funext y; calc y i * y j * y i = (y i * y i) * y j := by ring
            _ = y i * y j := by rw [zmod2_mul_self]
        rw [h1, D3_mul2 (fun _ _ => rfl) (fun _ _ => rfl)]
        symm
        refine Finset.sum_eq_zero fun t _ => ?_
        split_ifs with h
        · exfalso
          have hc : ({i, j, i} : Finset (Fin m)).card ≤ 2 := by
            have : ({i, j, i} : Finset (Fin m)) = {i, j} := by ext z; simp [or_comm]
            rw [this]; exact Finset.card_le_two
          rw [h, t.2] at hc; omega
        · rfl
      · by_cases hjl : j = l
        · subst hjl
          have h1 : (fun y : Fin m → F => y i * y j * y j) = fun y => y i * y j := by
            funext y; rw [mul_assoc, zmod2_mul_self]
          rw [h1, D3_mul2 (fun _ _ => rfl) (fun _ _ => rfl)]
          symm
          refine Finset.sum_eq_zero fun t _ => ?_
          split_ifs with h
          · exfalso
            have hc : ({i, j, j} : Finset (Fin m)).card ≤ 2 := by
              have : ({i, j, j} : Finset (Fin m)) = {i, j} := by ext z; simp
              rw [this]; exact Finset.card_le_two
            rw [h, t.2] at hc; omega
          · rfl
        · have hc : ({i, j, l} : Finset (Fin m)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hij, hil]),
                Finset.card_insert_of_notMem (by simp [hjl]),
                Finset.card_singleton]
          let t0 : T3 m := ⟨{i, j, l}, hc⟩
          have hsum : (∑ t : T3 m, if ({i, j, l} : Finset (Fin m)) = t.1
              then D3 (monomial t) a b e x else 0) = D3 (monomial t0) a b e x := by
            rw [Finset.sum_eq_single t0]
            · simp [t0]
            · intro t _ ht
              split_ifs with h
              · exact absurd (Subtype.ext h.symm) ht
              · rfl
            · intro h; exact absurd (Finset.mem_univ t0) h
          rw [hsum]
          have hmon : monomial t0 = fun y => y i * y j * y l := by
            funext y
            simp only [monomial, t0]
            rw [Finset.prod_insert (by simp [hij, hil]),
                Finset.prod_insert (by simp [hjl]),
                Finset.prod_singleton, mul_assoc]
          rw [hmon]
  have hLHS : D3 (cubic α) a b e x =
      ∑ t : T3 m, (∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m,
        if ({i, j, l} : Finset (Fin m)) = t.1 then coeff i j l else 0) *
        D3 (monomial t) a b e x := by
    change D3 (fun z => ∑ t : T3 m, α t * monomial t z) a b e x = _
    simp only [D3_sum, D3_const_mul, α]
  rw [hLHS]
  simp_rw [Finset.sum_mul, hD3_trip, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp

private lemma evalAt_surjective {m k : ℕ} (v : Fin k → (Fin m → F))
    (hv : LinearIndependent F v) : Function.Surjective (evalAt v) := by
  have hdual : ∀ p : Fin k, ∃ w : (Fin m → F) →ₗ[F] F,
      ∀ q : Fin k, w (v q) = if q = p then 1 else 0 := by
    intro p
    let b := Module.Basis.span hv
    let f0 : Submodule.span F (Set.range v) →ₗ[F] F :=
      b.constr F (fun q => if q = p then (1 : F) else 0)
    obtain ⟨w, hw⟩ := f0.exists_extend
    refine ⟨w, fun q => ?_⟩
    have hq : v q ∈ Submodule.span F (Set.range v) :=
      Submodule.subset_span ⟨q, rfl⟩
    have h1 := LinearMap.congr_fun hw ⟨v q, hq⟩
    simp only [LinearMap.comp_apply, Submodule.coe_subtype] at h1
    rw [h1]
    have hbq : b q = ⟨v q, hq⟩ := by simp [b, Module.Basis.span_apply]
    rw [← hbq, Module.Basis.constr_basis]
  choose w hw using hdual
  have hsingle : ∀ t0 : T3 k, ∃ α : T3 m → F, evalAt v α = Pi.single t0 1 := by
    intro t0
    let e0 := t0.1.orderEmbOfFin t0.2
    obtain ⟨α, hα⟩ := exists_cubic_D3_eq_mul3 (w (e0 0)) (w (e0 1)) (w (e0 2))
    refine ⟨α, ?_⟩
    funext t
    let e := t.1.orderEmbOfFin t.2
    change D3 (cubic α) (v (e 0)) (v (e 1)) (v (e 2)) 0 = (Pi.single t0 (1 : F) : T3 k → F) t
    rw [hα, Pi.single_apply]
    rw [D3_mul3 (map_add _) (map_add _) (map_add _)]
    simp only [hw]
    have he0_01 : e0 0 < e0 1 := e0.strictMono (by decide)
    have he0_12 : e0 1 < e0 2 := e0.strictMono (by decide)
    have he_01 : e 0 < e 1 := e.strictMono (by decide)
    have he_12 : e 1 < e 2 := e.strictMono (by decide)
    by_cases ht : t = t0
    · subst ht
      have h01 : e 0 ≠ e 1 := ne_of_lt he_01
      have h02 : e 0 ≠ e 2 := ne_of_lt (lt_trans he_01 he_12)
      have h12 : e 1 ≠ e 2 := ne_of_lt he_12
      simp [e, e0, h01, h02, h12, h01.symm, h02.symm, h12.symm]
    · simp only [ht, ↓reduceIte]
      have hne : ¬ (e 0 = e0 0 ∧ e 1 = e0 1 ∧ e 2 = e0 2) := by
        intro ⟨h0, h1, h2⟩
        apply ht
        apply Subtype.ext
        ext x
        rw [← Finset.mem_coe, ← Finset.mem_coe,
            ← Finset.range_orderEmbOfFin t.1 t.2, ← Finset.range_orderEmbOfFin t0.1 t0.2]
        have hall : ∀ y : Fin 3, (t.1.orderEmbOfFin t.2) y = (t0.1.orderEmbOfFin t0.2) y := by
          intro y; fin_cases y
          · exact h0
          · exact h1
          · exact h2
        simp only [Set.mem_range, hall]
      have hterm3 : (if e 0 = e0 2 then (1 : F) else 0) *
          ((if e 1 = e0 0 then (1 : F) else 0) * (if e 2 = e0 1 then (1 : F) else 0) +
           (if e 1 = e0 1 then (1 : F) else 0) * (if e 2 = e0 0 then (1 : F) else 0)) = 0 := by
        by_cases h : e 0 = e0 2
        · have hb0 : e 1 ≠ e0 0 := ne_of_gt (lt_trans (lt_trans he0_01 he0_12) (h ▸ he_01))
          have hb1 : e 1 ≠ e0 1 := ne_of_gt (lt_trans he0_12 (h ▸ he_01))
          simp [hb0, hb1]
        · simp [h]
      have hterm2 : (if e 0 = e0 1 then (1 : F) else 0) *
          ((if e 1 = e0 0 then (1 : F) else 0) * (if e 2 = e0 2 then (1 : F) else 0) +
           (if e 1 = e0 2 then (1 : F) else 0) * (if e 2 = e0 0 then (1 : F) else 0)) = 0 := by
        by_cases h : e 0 = e0 1
        · have hb0 : e 1 ≠ e0 0 := ne_of_gt (lt_trans he0_01 (h ▸ he_01))
          have hc0 : e 2 ≠ e0 0 := ne_of_gt (lt_trans he0_01 (lt_trans (h ▸ he_01) he_12))
          simp [hb0, hc0]
        · simp [h]
      have hsub : (if e 1 = e0 2 then (1 : F) else 0) * (if e 2 = e0 1 then (1 : F) else 0) = 0 := by
        by_cases h : e 1 = e0 2
        · have hc1 : e 2 ≠ e0 1 := ne_of_gt (lt_trans he0_12 (h ▸ he_12))
          simp [hc1]
        · simp [h]
      rw [hterm3, hterm2, hsub, add_zero, add_zero, add_zero]
      by_cases h0 : e 0 = e0 0
      · by_cases h1 : e 1 = e0 1
        · have h2 : e 2 ≠ e0 2 := fun h2 => hne ⟨h0, h1, h2⟩
          simp [h2]
        · simp [h1]
      · simp [h0]
  intro β
  choose α hα using hsingle
  refine ⟨∑ t0 : T3 k, β t0 • α t0, ?_⟩
  rw [map_sum]
  funext t
  simp only [map_smul, hα, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma card_ker_evalAt {m k : ℕ} (v : Fin k → (Fin m → F))
    (hv : LinearIndependent F v) :
    (Finset.univ.filter (fun α : T3 m → F => evalAt v α = 0)).card * 2 ^ Nat.choose k 3 =
      Fintype.card (T3 m → F) := by
  classical
  have hsurj := evalAt_surjective v hv
  have hcard_eq : (Finset.univ.filter (fun α : T3 m → F => evalAt v α = 0)).card =
      Fintype.card (LinearMap.ker (evalAt v)) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨α, hα⟩ => ⟨α, (Finset.mem_filter.mp hα).2⟩
        invFun := fun ⟨α, hα⟩ => ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hcard_eq]
  have hquot := (evalAt v).quotKerEquivOfSurjective hsurj
  have hqcard : Fintype.card ((T3 m → F) ⧸ LinearMap.ker (evalAt v)) = 2 ^ Nat.choose k 3 := by
    rw [Fintype.card_congr hquot.toEquiv, Fintype.card_fun, ZMod.card, card_T3]
  rw [← hqcard]
  simp only [← Nat.card_eq_fintype_card]
  exact (Submodule.card_eq_card_quotient_mul_card (LinearMap.ker (evalAt v))).symm

private lemma mk_lt_choose_three (m : ℕ) :
    let k := 3 * Nat.sqrt m + 4
    m * k < Nat.choose k 3 := by
  intro k
  have hk_pos : 0 < k := by dsimp [k]; omega
  have h6 : 6 * Nat.choose k 3 = k * (k - 1) * (k - 2) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose k 3
    have hd : k.descFactorial 3 = k * (k - 1) * (k - 2) := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
      ring
    have hf : Nat.factorial 3 = 6 := by decide
    rw [hd, hf] at h
    exact h.symm
  have hs : m < (Nat.sqrt m + 1) * (Nat.sqrt m + 1) := Nat.lt_succ_sqrt m
  have h6m : 6 * m < (k - 1) * (k - 2) := by
    have hk1 : k - 1 = 3 * Nat.sqrt m + 3 := rfl
    have hk2 : k - 2 = 3 * Nat.sqrt m + 2 := rfl
    rw [hk1, hk2]
    nlinarith
  have h6mk : 6 * (m * k) < 6 * Nat.choose k 3 := by
    rw [h6]
    calc 6 * (m * k) = k * (6 * m) := by ring
      _ < k * ((k - 1) * (k - 2)) := Nat.mul_lt_mul_of_pos_left h6m hk_pos
      _ = k * (k - 1) * (k - 2) := by ring
  omega

private lemma exists_good_cubic (m : ℕ) :
    let k := 3 * Nat.sqrt m + 4
    ∃ α : T3 m → F, ∀ v : Fin k → (Fin m → F),
      LinearIndependent F v → evalAt v α ≠ 0 := by
  classical
  intro k
  let V_indep : Finset (Fin k → (Fin m → F)) :=
    Finset.univ.filter (fun v => LinearIndependent F v)
  let bad : (Fin k → (Fin m → F)) → Finset (T3 m → F) :=
    fun v => Finset.univ.filter (fun α => evalAt v α = 0)
  let S_bad : Finset (T3 m → F) := V_indep.biUnion bad
  have hbound : S_bad.card * 2 ^ Nat.choose k 3 ≤
      2 ^ (m * k) * Fintype.card (T3 m → F) := by
    calc S_bad.card * 2 ^ Nat.choose k 3
        ≤ (∑ v ∈ V_indep, (bad v).card) * 2 ^ Nat.choose k 3 :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ v ∈ V_indep, (bad v).card * 2 ^ Nat.choose k 3 := Finset.sum_mul _ _ _
      _ = ∑ _v ∈ V_indep, Fintype.card (T3 m → F) := by
          refine Finset.sum_congr rfl fun v hv => ?_
          exact card_ker_evalAt v (Finset.mem_filter.mp hv).2
      _ = V_indep.card * Fintype.card (T3 m → F) := by simp
      _ ≤ (Finset.univ : Finset (Fin k → (Fin m → F))).card * Fintype.card (T3 m → F) :=
          Nat.mul_le_mul_right _ (Finset.card_le_univ _)
      _ = 2 ^ (m * k) * Fintype.card (T3 m → F) := by
          congr 1
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, ZMod.card,
              Fintype.card_fin, Fintype.card_fin, ← pow_mul]
  have hlt_pow : 2 ^ (m * k) < 2 ^ Nat.choose k 3 :=
    Nat.pow_lt_pow_right (by omega) (mk_lt_choose_three m)
  have hA_pos : 0 < Fintype.card (T3 m → F) := Fintype.card_pos
  have hstrict : S_bad.card * 2 ^ Nat.choose k 3 <
      Fintype.card (T3 m → F) * 2 ^ Nat.choose k 3 := by
    calc S_bad.card * 2 ^ Nat.choose k 3
        ≤ 2 ^ (m * k) * Fintype.card (T3 m → F) := hbound
      _ < 2 ^ Nat.choose k 3 * Fintype.card (T3 m → F) :=
          Nat.mul_lt_mul_of_pos_right hlt_pow hA_pos
      _ = Fintype.card (T3 m → F) * 2 ^ Nat.choose k 3 := mul_comm _ _
  have hcard_lt : S_bad.card < (Finset.univ : Finset (T3 m → F)).card := by
    rw [Finset.card_univ]
    exact Nat.lt_of_mul_lt_mul_right hstrict
  obtain ⟨α, _, hα⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  refine ⟨α, fun v hv heq => hα ?_⟩
  exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩

end CubicRankLowerBound

theorem t_7b892e88ede9 :
    ∃ C : ℕ, ∀ m : ℕ, let F := ZMod 2; let X := Fin m → F; let D := fun (f : X → F) (a x : X) => f (x + a) + f x; let Q := fun f : X → F => ∀ a b e x, D (D (D f a) b) e x = 0; ∃ c : X → F, (∀ a, Q (D c a)) ∧ ∀ (r : ℕ) (g : X → F) (l q : Fin r → X → F), Q g → (∀ i, Q (q i)) → (∀ i a b, l i (a + b) = l i a + l i b) → (∀ x, c x = g x + ∑ i, l i x * q i x) → m ≤ r + C * Nat.sqrt m + C := by
  refine ⟨3, fun m => ?_⟩
  dsimp only
  obtain ⟨α, hα⟩ := CubicRankLowerBound.exists_good_cubic m
  refine ⟨CubicRankLowerBound.cubic α, ?_, ?_⟩
  · intro a b e d x
    exact CubicRankLowerBound.D4_cubic α a b e d x
  · intro r g l q hg _ hl hc
    by_contra hlt
    have hrm : r + (3 * Nat.sqrt m + 4) ≤ m := by omega
    let L : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
      { toFun := fun x i => l i x
        map_add' := fun x y => by funext i; exact hl i x y
        map_smul' := fun s x => by
          funext i
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
          rcases CubicRankLowerBound.zmod2_eq_zero_or_one s with rfl | rfl
          · simp only [zero_smul, zero_mul]
            have h0 : l i 0 = l i 0 + l i 0 := by simpa using hl i 0 0
            rw [CubicRankLowerBound.zmod2_add_self] at h0
            exact h0
          · simp }
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    rw [Module.finrank_fin_fun] at hrn
    have hrange : Module.finrank (ZMod 2) (LinearMap.range L) ≤ r := by
      calc Module.finrank (ZMod 2) (LinearMap.range L)
          ≤ Module.finrank (ZMod 2) (Fin r → ZMod 2) := Submodule.finrank_le _
        _ = r := Module.finrank_fin_fun (ZMod 2)
    have hker : 3 * Nat.sqrt m + 4 ≤ Module.finrank (ZMod 2) (LinearMap.ker L) := by omega
    let B := Module.finBasis (ZMod 2) (LinearMap.ker L)
    let f_emb : Fin (3 * Nat.sqrt m + 4) → Fin (Module.finrank (ZMod 2) (LinearMap.ker L)) :=
      Fin.castLE hker
    let v : Fin (3 * Nat.sqrt m + 4) → (Fin m → ZMod 2) := fun j => (B (f_emb j)).1
    have hv_mem : ∀ j, v j ∈ LinearMap.ker L := fun j => (B (f_emb j)).2
    have hv_indep : LinearIndependent (ZMod 2) v :=
      (B.linearIndependent.comp f_emb (Fin.castLE_injective hker)).map'
        (LinearMap.ker L).subtype (Submodule.ker_subtype _)
    have hcg : ∀ x ∈ LinearMap.ker L, CubicRankLowerBound.cubic α x = g x := by
      intro x hx
      rw [hc x]
      have hsum : (∑ i : Fin r, l i x * q i x) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hi : l i x = 0 := congr_fun hx i
        rw [hi, zero_mul]
      rw [hsum, add_zero]
    apply hα v hv_indep
    funext t
    change CubicRankLowerBound.D3 (CubicRankLowerBound.cubic α)
      (v ((t.1.orderEmbOfFin t.2) 0)) (v ((t.1.orderEmbOfFin t.2) 1))
      (v ((t.1.orderEmbOfFin t.2) 2)) 0 = 0
    rw [CubicRankLowerBound.D3_eq_of_eq_on hcg (hv_mem _) (hv_mem _) (hv_mem _) (Submodule.zero_mem _)]
    exact hg _ _ _ 0

#print axioms t_7b892e88ede9
