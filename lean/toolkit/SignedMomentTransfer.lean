import Mathlib

/-!
# Signed-Moment Transfer from ±1 Basis to {0,1} Basis over an OrderedRing
(hub pnp 30p t0 L2 certified-cut row `93ff51e7f706`, `CROWN_189B`, piece 2 of 4, depth 1;
council `hunt/2026-12-20-2328`, Celestia)

Given a degree-`2*t` pseudo-expectation `f : List (Fin n) → R` in the ±1 basis over an
arbitrary `Lean.Grind.OrderedRing R` (symmetric under list permutation, positive on `[]`,
idempotent on duplicates, vanishing on 3-XOR clauses `c` with parity `b`, and PSD/SoS
positive on linear combinations of monomials of degree `≤ t`), constructs the scaled {0,1}
pseudo-expectation `g : List (Fin n) → R` with denominator cleared by `(2 : R) ^ (2 * t)`
and proves exact transfer of Perm-invariance, positivity, idempotency, 3-XOR clause vanishing,
SoS/PSD positivity, and `0 ≤ e g w ∧ e g w = e g (w ++ w)`.
Includes break test `break_positivity_requires_f_nil_pos`.
Mathlib only; no hub imports, no statement changed. Created with AI assistance.
-/

namespace SignedMomentTransfer

-- Proof of OpenGoat pnp task 93ff51e7f706 (piece 2 of 4 of certified cut, CROWN_189B)
-- Pure Lean 4 core (no Mathlib imports).


section Core
variable {n : Nat} {R : Type} [Lean.Grind.CommRing R]

abbrev Lit (n : Nat) := Fin n × Bool
abbrev W (n : Nat) := List (Lit n)

def sg (b : Bool) : R := if b then (-1 : R) else 1

def evalEAt (g : List (Fin n) → R) (w : W n) (u : List (Fin n)) : R :=
  (w.foldr (fun a f s => if a.2 then f (a.1 :: s) else f s - f (a.1 :: s)) g) u

def evalE (g : List (Fin n) → R) (w : W n) : R :=
  evalEAt g w []

def phiAt (f : List (Fin n) → R) (w : W n) (s : List (Fin n)) : R :=
  (w.foldr (fun a z u => z u + sg a.2 * z (a.1 :: u)) f) s

def boolAt (f : List (Fin n) → R) (u s : List (Fin n)) : R :=
  (u.foldr (fun v z r => z r - z (v :: r)) f) s

def gOf (t : Nat) (f : List (Fin n) → R) (u : List (Fin n)) : R :=
  (2 : R) ^ (2 * t - u.length) * boolAt f u []

theorem sg_mul_sg (b : Bool) : (sg b : R) * sg b = 1 := by
  cases b <;> simp [sg] <;> grind

theorem boolAt_nil (f : List (Fin n) → R) (s : List (Fin n)) :
    boolAt f [] s = f s := rfl

theorem boolAt_cons (f : List (Fin n) → R) (v : Fin n) (u s : List (Fin n)) :
    boolAt f (v :: u) s = boolAt f u s - boolAt f u (v :: s) := rfl

theorem phiAt_nil (f : List (Fin n) → R) (s : List (Fin n)) :
    phiAt f [] s = f s := rfl

theorem phiAt_cons (f : List (Fin n) → R) (a : Lit n) (w : W n) (s : List (Fin n)) :
    phiAt f (a :: w) s = phiAt f w s + sg a.2 * phiAt f w (a.1 :: s) := rfl

theorem evalEAt_nil (g : List (Fin n) → R) (u : List (Fin n)) :
    evalEAt g [] u = g u := rfl

theorem evalEAt_cons (g : List (Fin n) → R) (a : Lit n) (w : W n) (u : List (Fin n)) :
    evalEAt g (a :: w) u =
      if a.2 then evalEAt g w (a.1 :: u) else evalEAt g w u - evalEAt g w (a.1 :: u) := rfl

theorem boolAt_perm_s (f : List (Fin n) → R) (hf : ∀ u v, List.Perm u v → f u = f v)
    (u : List (Fin n)) : ∀ {s₁ s₂}, List.Perm s₁ s₂ → boolAt f u s₁ = boolAt f u s₂ := by
  induction u with
  | nil => intro s₁ s₂ h; exact hf s₁ s₂ h
  | cons v u ih =>
    intro s₁ s₂ h
    simp only [boolAt_cons, ih h, ih (h.cons v)]

theorem boolAt_perm_u (f : List (Fin n) → R) (hf : ∀ u v, List.Perm u v → f u = f v) :
    ∀ {u₁ u₂}, List.Perm u₁ u₂ → ∀ s, boolAt f u₁ s = boolAt f u₂ s := by
  intro u₁ u₂ h
  induction h with
  | nil => intro s; rfl
  | cons x _ ih =>
    intro s
    simp only [boolAt_cons, ih]
  | swap x y l =>
    intro s
    simp only [boolAt_cons]
    have hxy : boolAt f l (x :: y :: s) = boolAt f l (y :: x :: s) :=
      boolAt_perm_s f hf l (List.Perm.swap y x s)
    grind
  | trans _ _ ih1 ih2 =>
    intro s; exact (ih1 s).trans (ih2 s)

theorem gOf_perm (t : Nat) (f : List (Fin n) → R) (hf : ∀ u v, List.Perm u v → f u = f v)
    {u v : List (Fin n)} (h : List.Perm u v) : gOf t f u = gOf t f v := by
  unfold gOf
  rw [h.length_eq, boolAt_perm_u f hf h []]

theorem phiAt_perm_s (f : List (Fin n) → R) (hf : ∀ u v, List.Perm u v → f u = f v)
    (w : W n) : ∀ {s₁ s₂}, List.Perm s₁ s₂ → phiAt f w s₁ = phiAt f w s₂ := by
  induction w with
  | nil => intro s₁ s₂ h; exact hf s₁ s₂ h
  | cons a w ih =>
    intro s₁ s₂ h
    simp only [phiAt_cons, ih h, ih (h.cons a.1)]

theorem phiAt_sub (h₁ h₂ : List (Fin n) → R) (w : W n) (s : List (Fin n)) :
    phiAt (fun u => h₁ u - h₂ u) w s = phiAt h₁ w s - phiAt h₂ w s := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    simp only [phiAt_cons, ih]
    grind

theorem phiAt_shift (h : List (Fin n) → R) (hh : ∀ u v, List.Perm u v → h u = h v)
    (v : Fin n) (w : W n) (s : List (Fin n)) :
    phiAt (fun u => h (v :: u)) w s = phiAt h w (v :: s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    simp only [phiAt_cons, ih]
    have hswap : phiAt h w (v :: a.1 :: s) = phiAt h w (a.1 :: v :: s) :=
      phiAt_perm_s h hh w (List.Perm.swap a.1 v s)
    rw [hswap]

theorem pow_two_succ (k : Nat) : (2 : R) ^ (k + 1) = (2 : R) * (2 : R) ^ k := by
  induction k with
  | zero => grind
  | succ k ih =>
    grind

theorem evalEAt_eq (t : Nat) (f : List (Fin n) → R) (hf : ∀ u v, List.Perm u v → f u = f v)
    (w : W n) : ∀ (u : List (Fin n)), w.length + u.length ≤ 2 * t →
    evalEAt (gOf t f) w u = (2 : R) ^ (2 * t - (w.length + u.length)) * phiAt (boolAt f u) w [] := by
  induction w with
  | nil =>
    intro u _
    simp [evalEAt_nil, phiAt_nil, gOf]
  | cons a w ih =>
    intro u hlen
    have hlen1 : w.length + (a.1 :: u).length ≤ 2 * t := by
      simp only [List.length_cons] at hlen ⊢; omega
    have hlen0 : w.length + u.length ≤ 2 * t := by
      simp only [List.length_cons] at hlen; omega
    have hbool_perm : ∀ s₁ s₂, List.Perm s₁ s₂ → boolAt f u s₁ = boolAt f u s₂ :=
      fun s₁ s₂ h => boolAt_perm_s f hf u h
    have hcons_eq : phiAt (boolAt f (a.1 :: u)) w [] =
        phiAt (boolAt f u) w [] - phiAt (boolAt f u) w [a.1] := by
      have h1 : boolAt f (a.1 :: u) = fun s => boolAt f u s - boolAt f u (a.1 :: s) := rfl
      rw [h1, phiAt_sub, phiAt_shift (boolAt f u) hbool_perm a.1 w []]
    have hlen_eq : w.length + (a.1 :: u).length = (a :: w).length + u.length := by
      simp only [List.length_cons]; omega
    rw [evalEAt_cons]
    cases hb : a.2 with
    | true =>
      simp only [ite_true]
      rw [ih (a.1 :: u) hlen1, hlen_eq, hcons_eq, phiAt_cons]
      simp only [hb, sg]
      grind
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [ih u hlen0, ih (a.1 :: u) hlen1, hlen_eq, hcons_eq, phiAt_cons]
      simp only [hb, sg]
      have hexp : 2 * t - (w.length + u.length) = (2 * t - ((a :: w).length + u.length)) + 1 := by
        simp only [List.length_cons] at hlen ⊢; omega
      rw [hexp, pow_two_succ]
      grind

theorem evalE_eq (t : Nat) (f : List (Fin n) → R) (hf : ∀ u v, List.Perm u v → f u = f v)
    (w : W n) (hw : w.length ≤ 2 * t) :
    evalE (gOf t f) w = (2 : R) ^ (2 * t - w.length) * phiAt f w [] := by
  have h := evalEAt_eq t f hf w [] (by simpa using hw)
  have hbf : boolAt f [] = f := rfl
  rw [hbf] at h
  simpa [evalE] using h

theorem phiAt_perm_w (f : List (Fin n) → R) (hf : ∀ u v, List.Perm u v → f u = f v) :
    ∀ {w₁ w₂ : W n}, List.Perm w₁ w₂ → ∀ s, phiAt f w₁ s = phiAt f w₂ s := by
  intro w₁ w₂ h
  induction h with
  | nil => intro s; rfl
  | cons a _ ih =>
    intro s
    simp only [phiAt_cons, ih]
  | swap a b l =>
    intro s
    simp only [phiAt_cons]
    have hab : phiAt f l (a.1 :: b.1 :: s) = phiAt f l (b.1 :: a.1 :: s) :=
      phiAt_perm_s f hf l (List.Perm.swap b.1 a.1 s)
    grind
  | trans _ _ ih1 ih2 =>
    intro s; exact (ih1 s).trans (ih2 s)

theorem phiAt_append (f : List (Fin n) → R) (w₁ w₂ : W n) (s : List (Fin n)) :
    phiAt f (w₁ ++ w₂) s = phiAt (phiAt f w₂) w₁ s := by
  induction w₁ generalizing s with
  | nil => rfl
  | cons a w₁ ih =>
    simp only [List.cons_append, phiAt_cons, ih]

theorem phiAt_sq_s (f : List (Fin n) → R) (hf : ∀ u v, List.Perm u v → f u = f v)
    (hsq : ∀ v w, f (v :: v :: w) = f w) (v : Fin n) (w : W n) (s : List (Fin n)) :
    phiAt f w (v :: v :: s) = phiAt f w s := by
  induction w generalizing s with
  | nil => exact hsq v s
  | cons a w ih =>
    simp only [phiAt_cons, ih]
    have h1 : phiAt f w (a.1 :: v :: v :: s) = phiAt f w (v :: v :: a.1 :: s) := by
      apply phiAt_perm_s f hf w
      exact (List.Perm.swap v a.1 (v :: s)).trans ((List.Perm.swap v a.1 s).cons v)
    rw [h1, ih (a.1 :: s)]

theorem phiAt_dup (f : List (Fin n) → R) (hf : ∀ u v, List.Perm u v → f u = f v)
    (hsq : ∀ v w, f (v :: v :: w) = f w) (a : Lit n) (w : W n) (s : List (Fin n)) :
    phiAt f (a :: a :: w) s = (2 : R) * phiAt f (a :: w) s := by
  simp only [phiAt_cons, phiAt_sq_s f hf hsq]
  have hs : (sg a.2 : R) * sg a.2 = 1 := sg_mul_sg a.2
  grind

theorem phiAt_self_append (f : List (Fin n) → R) (hf : ∀ u v, List.Perm u v → f u = f v)
    (hsq : ∀ v w, f (v :: v :: w) = f w) (w : W n) (s : List (Fin n)) :
    phiAt f (w ++ w) s = (2 : R) ^ w.length * phiAt f w s := by
  induction w generalizing s with
  | nil => simp [phiAt_nil]; grind
  | cons a w ih =>
    have hperm : List.Perm ((a :: w) ++ (a :: w)) (a :: a :: (w ++ w)) := by
      simp only [List.cons_append]
      exact (List.perm_middle (l₁ := w) (l₂ := w) (a := a)).cons a
    rw [phiAt_perm_w f hf hperm s, phiAt_dup f hf hsq a (w ++ w) s]
    simp only [phiAt_cons, ih, List.length_cons, pow_two_succ]
    grind

-- Expansion of phiAt into a list of (coeff, monomial) pairs
def expand (w : W n) : List (R × List (Fin n)) :=
  match w with
  | [] => [(1, [])]
  | a :: w => expand w ++ (expand w).map (fun p => (sg a.2 * p.1, a.1 :: p.2))

theorem expand_len (w : W n) : ∀ p ∈ expand (R := R) w, p.2.length ≤ w.length := by
  induction w with
  | nil =>
    intro p hp
    simp [expand] at hp
    rcases hp with rfl
    simp
  | cons a w ih =>
    intro p hp
    simp only [expand, List.mem_append, List.mem_map] at hp
    rcases hp with hp | ⟨q, hq, rfl⟩
    · have := ih p hp; simp only [List.length_cons]; omega
    · have := ih q hq; simp only [List.length_cons]; omega

theorem list_sum_append (l₁ l₂ : List R) : (l₁ ++ l₂).sum = l₁.sum + l₂.sum := by
  induction l₁ with
  | nil => simp; grind
  | cons x l₁ ih =>
    simp only [List.cons_append, List.sum_cons, ih]
    grind

theorem list_sum_mul_left (c : R) (l : List R) :
    (l.map (fun x => c * x)).sum = c * l.sum := by
  induction l with
  | nil => simp; grind
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

theorem list_sum_flatMap {α : Type} (l : List α) (f : α → List R) :
    (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, list_sum_append, List.map_cons, List.sum_cons, ih]

theorem phiAt_eq_expand (f : List (Fin n) → R) (hf : ∀ u v, List.Perm u v → f u = f v)
    (w : W n) (s : List (Fin n)) :
    phiAt f w s = ((expand w).map (fun p => p.1 * f (p.2 ++ s))).sum := by
  induction w generalizing s with
  | nil =>
    simp [phiAt_nil, expand]; grind
  | cons a w ih =>
    rw [phiAt_cons, ih s, ih (a.1 :: s)]
    simp only [expand, List.map_append, list_sum_append, List.map_map]
    congr 1
    rw [← list_sum_mul_left (sg a.2)]
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply]
    have hperm : List.Perm (p.2 ++ a.1 :: s) ((a.1 :: p.2) ++ s) := by
      simp [List.cons_append]
    rw [hf _ _ hperm]
    grind

theorem phiAt_append_expand (f : List (Fin n) → R) (hf : ∀ u v, List.Perm u v → f u = f v)
    (w₁ w₂ : W n) :
    phiAt f (w₁ ++ w₂) [] =
      ((expand w₁).map (fun p => ((expand w₂).map (fun q => p.1 * q.1 * f (p.2 ++ q.2))).sum)).sum := by
  rw [phiAt_append]
  have hphi2_perm : ∀ u v, List.Perm u v → phiAt f w₂ u = phiAt f w₂ v :=
    fun u v h => phiAt_perm_s f hf w₂ h
  rw [phiAt_eq_expand (phiAt f w₂) hphi2_perm w₁ []]
  congr 1
  apply List.map_congr_left
  intro p _
  simp only [List.append_nil]
  rw [phiAt_eq_expand f hf w₂ p.2, ← list_sum_mul_left p.1, List.map_map]
  congr 1
  apply List.map_congr_left
  intro q _
  simp only [Function.comp_apply]
  rw [hf (q.2 ++ p.2) (p.2 ++ q.2) List.perm_append_comm]
  grind

theorem pow_two_add (a b : Nat) : (2 : R) ^ (a + b) = (2 : R) ^ a * (2 : R) ^ b := by
  induction a with
  | zero => simp; grind
  | succ a ih =>
    have h : a + 1 + b = (a + b) + 1 := by omega
    rw [h, pow_two_succ, pow_two_succ, ih]
    grind

-- Clause vanishing for 3-XOR clauses
theorem phiAt_clause3 (f : List (Fin n) → R)
    (hf : ∀ u v, List.Perm u v → f u = f v)
    (hsq : ∀ v w, f (v :: v :: w) = f w)
    (v₁ v₂ v₃ : Fin n) (a b r : Bool) (s : List (Fin n))
    (h0 : f (s ++ [v₁, v₂, v₃]) = sg r * f s)
    (h1 : f ((v₁ :: s) ++ [v₁, v₂, v₃]) = sg r * f (v₁ :: s))
    (h2 : f ((v₂ :: s) ++ [v₁, v₂, v₃]) = sg r * f (v₂ :: s))
    (h3 : f ((v₃ :: s) ++ [v₁, v₂, v₃]) = sg r * f (v₃ :: s)) :
    phiAt f [(v₁, a), (v₂, b), (v₃, !(a ^^ b ^^ r))] s = 0 := by
  simp only [phiAt_cons, phiAt_nil]
  have e321 : f (v₃ :: v₂ :: v₁ :: s) = sg r * f s := by
    have hp1 : List.Perm (v₃ :: v₂ :: v₁ :: s) (v₁ :: v₂ :: v₃ :: s) := by
      have p1 : List.Perm (v₃ :: v₂ :: v₁ :: s) (v₂ :: v₃ :: v₁ :: s) := List.Perm.swap v₂ v₃ (v₁ :: s)
      have p2 : List.Perm (v₂ :: v₃ :: v₁ :: s) (v₂ :: v₁ :: v₃ :: s) := (List.Perm.swap v₁ v₃ s).cons v₂
      have p3 : List.Perm (v₂ :: v₁ :: v₃ :: s) (v₁ :: v₂ :: v₃ :: s) := List.Perm.swap v₁ v₂ (v₃ :: s)
      exact (p1.trans p2).trans p3
    have hp2 : List.Perm (v₁ :: v₂ :: v₃ :: s) (s ++ [v₁, v₂, v₃]) := by
      simpa using (List.perm_append_comm (l₁ := [v₁, v₂, v₃]) (l₂ := s))
    rw [hf _ _ (hp1.trans hp2), h0]
  have e32 : f (v₃ :: v₂ :: s) = sg r * f (v₁ :: s) := by
    rw [← hsq v₁ (v₃ :: v₂ :: s)]
    have hp1 : List.Perm (v₁ :: v₁ :: v₃ :: v₂ :: s) (v₁ :: v₂ :: v₃ :: v₁ :: s) := by
      have p1 : List.Perm (v₁ :: v₃ :: v₂ :: s) (v₁ :: v₂ :: v₃ :: s) := (List.Perm.swap v₂ v₃ s).cons v₁
      have p2 : List.Perm (v₁ :: v₁ :: v₂ :: v₃ :: s) (v₁ :: v₂ :: v₁ :: v₃ :: s) := (List.Perm.swap v₂ v₁ (v₃ :: s)).cons v₁
      have p3 : List.Perm (v₁ :: v₂ :: v₁ :: v₃ :: s) (v₁ :: v₂ :: v₃ :: v₁ :: s) := ((List.Perm.swap v₃ v₁ s).cons v₂).cons v₁
      exact ((p1.cons v₁).trans p2).trans p3
    have hp2 : List.Perm (v₁ :: v₂ :: v₃ :: v₁ :: s) ((v₁ :: s) ++ [v₁, v₂, v₃]) := by
      simpa using (List.perm_append_comm (l₁ := [v₁, v₂, v₃]) (l₂ := v₁ :: s))
    rw [hf _ _ (hp1.trans hp2), h1]
  have e31 : f (v₃ :: v₁ :: s) = sg r * f (v₂ :: s) := by
    rw [← hsq v₂ (v₃ :: v₁ :: s)]
    have hp1 : List.Perm (v₂ :: v₂ :: v₃ :: v₁ :: s) (v₁ :: v₂ :: v₃ :: v₂ :: s) := by
      have p1 : List.Perm (v₂ :: v₂ :: v₃ :: v₁ :: s) (v₂ :: v₂ :: v₁ :: v₃ :: s) :=
        ((List.Perm.swap v₁ v₃ s).cons v₂).cons v₂
      have p2 : List.Perm (v₂ :: v₂ :: v₁ :: v₃ :: s) (v₂ :: v₁ :: v₂ :: v₃ :: s) :=
        (List.Perm.swap v₁ v₂ (v₃ :: s)).cons v₂
      have p3 : List.Perm (v₂ :: v₁ :: v₂ :: v₃ :: s) (v₁ :: v₂ :: v₂ :: v₃ :: s) :=
        List.Perm.swap v₁ v₂ (v₂ :: v₃ :: s)
      have p4 : List.Perm (v₁ :: v₂ :: v₂ :: v₃ :: s) (v₁ :: v₂ :: v₃ :: v₂ :: s) :=
        ((List.Perm.swap v₃ v₂ s).cons v₂).cons v₁
      exact ((p1.trans p2).trans p3).trans p4
    have hp2 : List.Perm (v₁ :: v₂ :: v₃ :: v₂ :: s) ((v₂ :: s) ++ [v₁, v₂, v₃]) := by
      simpa using (List.perm_append_comm (l₁ := [v₁, v₂, v₃]) (l₂ := v₂ :: s))
    rw [hf _ _ (hp1.trans hp2), h2]
  have e21 : f (v₂ :: v₁ :: s) = sg r * f (v₃ :: s) := by
    rw [← hsq v₃ (v₂ :: v₁ :: s)]
    have hp1 : List.Perm (v₃ :: v₃ :: v₂ :: v₁ :: s) (v₁ :: v₂ :: v₃ :: v₃ :: s) := by
      have p1 : List.Perm (v₃ :: v₃ :: v₂ :: v₁ :: s) (v₃ :: v₃ :: v₁ :: v₂ :: s) :=
        ((List.Perm.swap v₁ v₂ s).cons v₃).cons v₃
      have p2 : List.Perm (v₃ :: v₃ :: v₁ :: v₂ :: s) (v₃ :: v₁ :: v₃ :: v₂ :: s) :=
        (List.Perm.swap v₁ v₃ (v₂ :: s)).cons v₃
      have p3 : List.Perm (v₃ :: v₁ :: v₃ :: v₂ :: s) (v₁ :: v₃ :: v₃ :: v₂ :: s) :=
        List.Perm.swap v₁ v₃ (v₃ :: v₂ :: s)
      have p4 : List.Perm (v₁ :: v₃ :: v₃ :: v₂ :: s) (v₁ :: v₃ :: v₂ :: v₃ :: s) :=
        ((List.Perm.swap v₂ v₃ s).cons v₃).cons v₁
      have p5 : List.Perm (v₁ :: v₃ :: v₂ :: v₃ :: s) (v₁ :: v₂ :: v₃ :: v₃ :: s) :=
        (List.Perm.swap v₂ v₃ (v₃ :: s)).cons v₁
      exact (((p1.trans p2).trans p3).trans p4).trans p5
    have hp2 : List.Perm (v₁ :: v₂ :: v₃ :: v₃ :: s) ((v₃ :: s) ++ [v₁, v₂, v₃]) := by
      simpa using (List.perm_append_comm (l₁ := [v₁, v₂, v₃]) (l₂ := v₃ :: s))
    rw [hf _ _ (hp1.trans hp2), h3]
  rw [e321, e32, e31, e21]
  cases a <;> cases b <;> cases r <;> simp [sg] <;> grind

end Core

-- Exact target theorem statement of OpenGoat pnp row 93ff51e7f706
theorem signed_moment_transfer_93ff51e7f706 :
∀ (n m t : Nat) (E : Fin m → List (Fin n)) (r : Fin m → Bool) (R : Type) [Lean.Grind.CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R] (f : List (Fin n) → R),
let W := List (Fin n × Bool)
let e (g : List (Fin n) → R) (w : W) := (w.foldr (fun a f u => if a.2 then f (a.1::u) else f u-f (a.1::u)) g) []
let sg (b : Bool) := if b then ((-1) : R) else 1
let P := (List.finRange m).flatMap (fun i => let p (a b : Bool) := (E i).zip [a,b,!(a ^^ b ^^ r i)]; [p false false,p false true,p true false,p true true])
(∀ i, (E i).Nodup ∧ (E i).length=3) →
(∀ u v, List.Perm u v → f u=f v) ∧ f []=1 ∧ (∀ v w, f (v::v::w)=f w) ∧ (∀ i (w : List (Fin n)), w.length+3 ≤ 2*t+3 → f (w++E i)=sg (r i)*f w) ∧ (∀ Q : List (R × List (Fin n)), (∀ a ∈ Q, a.2.length ≤ t) → 0 ≤ (Q.map (fun x => (Q.map (fun y => x.1*y.1*f (x.2++y.2))).sum)).sum) →
∃ g : List (Fin n) → R, ((∀ u v, List.Perm u v → g u=g v) ∧ 0<g [] ∧ (∀ v (w : W), w.length+2 ≤ 2*t → e g ((v,true)::(v,true)::w)=e g ((v,true)::w)) ∧ (∀ C ∈ P, ∀ w : W, C.length+w.length ≤ 2*t → e g (C++w)=0) ∧ ∀ Q : List (R × W), (∀ a ∈ Q, a.2.length ≤ t) → 0 ≤ (Q.map (fun x => (Q.map (fun y => x.1*y.1*e g (x.2++y.2))).sum)).sum) ∧ g []=2^(2*t) ∧
  (∀ w : W, w.length ≤ 2*t → e g w=2^(2*t-w.length)*(w.foldr (fun a z u => z u+sg a.2*z (a.1::u)) f) []) ∧ ∀ w : W, w.length ≤ t → 0 ≤ e g w ∧ e g w=e g (w++w) := by
  intro n m t E r R _ _ _ _ _ _ f W e sg_loc P hE ⟨hf_perm, hf_nil, hf_sq, hf_cl, hf_psd⟩
  refine ⟨gOf t f, ?_⟩
  have h_e_eq : ∀ w : W, w.length ≤ 2 * t →
      e (gOf t f) w = (2 : R) ^ (2 * t - w.length) * phiAt f w [] := by
    intro w hw
    exact evalE_eq t f hf_perm w hw
  have h_gnil : gOf t f [] = (2 : R) ^ (2 * t) := by
    simp [gOf, boolAt_nil, hf_nil]; grind
  have h_pos : (0 : R) < gOf t f [] := by
    rw [h_gnil]
    have hpow : ∀ k : Nat, (0 : R) < (2 : R) ^ k := by
      intro k
      induction k with
      | zero => grind
      | succ k ih =>
        rw [pow_two_succ]
        grind
    exact hpow (2 * t)
  have h_perm : ∀ u v, List.Perm u v → gOf t f u = gOf t f v :=
    fun u v h => gOf_perm t f hf_perm h
  have h_idem : ∀ v (w : W), w.length + 2 ≤ 2 * t →
      e (gOf t f) ((v, true) :: (v, true) :: w) = e (gOf t f) ((v, true) :: w) := by
    intro v w hw
    rw [h_e_eq _ (by simp only [List.length_cons]; omega)]
    rw [h_e_eq _ (by simp only [List.length_cons]; omega)]
    rw [phiAt_dup f hf_perm hf_sq (v, true) w []]
    have hexp : 2 * t - ((v, true) :: w).length = (2 * t - ((v, true) :: (v, true) :: w).length) + 1 := by
      simp only [List.length_cons] at hw ⊢; omega
    rw [hexp, pow_two_succ]
    grind
  have h_clause : ∀ C ∈ P, ∀ w : W, C.length + w.length ≤ 2 * t → e (gOf t f) (C ++ w) = 0 := by
    intro C hC w hlen
    rw [h_e_eq (C ++ w) (by rw [List.length_append]; exact hlen)]
    dsimp only [P] at hC
    rw [List.mem_flatMap] at hC
    rcases hC with ⟨i, _, hCi⟩
    have hEi := (hE i).2
    cases hEi_eq : E i with
    | nil => simp [hEi_eq] at hEi
    | cons v₁ l₁ =>
      cases l₁ with
      | nil => simp [hEi_eq] at hEi
      | cons v₂ l₂ =>
        cases l₂ with
        | nil => simp [hEi_eq] at hEi
        | cons v₃ l₃ =>
          cases l₃ with
          | cons v₄ l₄ => simp [hEi_eq] at hEi
          | nil =>
            have hC_shape : ∃ a b : Bool, C = [(v₁, a), (v₂, b), (v₃, !(a ^^ b ^^ r i))] := by
              simp only [hEi_eq, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hCi
              rcases hCi with rfl | rfl | rfl | rfl
              · exact ⟨false, false, rfl⟩
              · exact ⟨false, true, rfl⟩
              · exact ⟨true, false, rfl⟩
              · exact ⟨true, true, rfl⟩
            rcases hC_shape with ⟨a, b, rfl⟩
            have hw_len : w.length + 3 ≤ 2 * t := by
              simp only [List.length_cons, List.length_nil] at hlen; omega
            have hperm : List.Perm ([(v₁, a), (v₂, b), (v₃, !(a ^^ b ^^ r i))] ++ w)
                (w ++ [(v₁, a), (v₂, b), (v₃, !(a ^^ b ^^ r i))]) := List.perm_append_comm
            rw [phiAt_perm_w f hf_perm hperm [], phiAt_append]
            have hphiC_perm : ∀ u v, List.Perm u v →
                phiAt f [(v₁, a), (v₂, b), (v₃, !(a ^^ b ^^ r i))] u =
                phiAt f [(v₁, a), (v₂, b), (v₃, !(a ^^ b ^^ r i))] v :=
              fun u v h => phiAt_perm_s f hf_perm _ h
            rw [phiAt_eq_expand _ hphiC_perm w []]
            have hall_zero : ∀ p ∈ expand (R := R) w,
                p.1 * phiAt f [(v₁, a), (v₂, b), (v₃, !(a ^^ b ^^ r i))] (p.2 ++ []) = 0 := by
              intro p hp
              have hplen : p.2.length ≤ w.length := expand_len w p hp
              simp only [List.append_nil]
              have hcl : ∀ (s : List (Fin n)), s.length + 3 ≤ 2 * t + 3 →
                  f (s ++ [v₁, v₂, v₃]) = sg (r i) * f s := by
                intro s hs
                have := hf_cl i s hs
                rw [hEi_eq] at this
                exact this
              have hzero : phiAt f [(v₁, a), (v₂, b), (v₃, !(a ^^ b ^^ r i))] p.2 = 0 :=
                phiAt_clause3 f hf_perm hf_sq v₁ v₂ v₃ a b (r i) p.2
                  (hcl p.2 (by omega))
                  (hcl (v₁ :: p.2) (by simp only [List.length_cons]; omega))
                  (hcl (v₂ :: p.2) (by simp only [List.length_cons]; omega))
                  (hcl (v₃ :: p.2) (by simp only [List.length_cons]; omega))
              rw [hzero]; grind
            have hsum_zero : ∀ l : List (R × List (Fin n)),
                (∀ p ∈ l, p.1 * phiAt f [(v₁, a), (v₂, b), (v₃, !(a ^^ b ^^ r i))] (p.2 ++ []) = 0) →
                (l.map (fun p => p.1 * phiAt f [(v₁, a), (v₂, b), (v₃, !(a ^^ b ^^ r i))] (p.2 ++ []))).sum = 0 := by
              intro l hl
              induction l with
              | nil => rfl
              | cons p l ih =>
                simp only [List.map_cons, List.sum_cons]
                rw [hl p (List.mem_cons_self ..), ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
                grind
            rw [hsum_zero (expand w) hall_zero]; grind
  have h_psd : ∀ Q : List (R × W), (∀ a ∈ Q, a.2.length ≤ t) →
      0 ≤ (Q.map (fun x => (Q.map (fun y => x.1 * y.1 * e (gOf t f) (x.2 ++ y.2))).sum)).sum := by
    intro Q hQ
    let expQ : List (R × List (Fin n)) :=
      Q.flatMap (fun x => (expand x.2).map (fun p => (x.1 * (2 : R) ^ (t - x.2.length) * p.1, p.2)))
    have hexpQ_len : ∀ a ∈ expQ, a.2.length ≤ t := by
      intro a ha
      simp only [expQ, List.mem_flatMap, List.mem_map] at ha
      rcases ha with ⟨x, hx, p, hp, rfl⟩
      dsimp only
      have h1 := expand_len x.2 p hp
      have h2 := hQ x hx
      omega
    have hpsd' := hf_psd expQ hexpQ_len
    have hsum_eq :
        (expQ.map (fun x => (expQ.map (fun y => x.1 * y.1 * f (x.2 ++ y.2))).sum)).sum =
        (Q.map (fun x => (Q.map (fun y => x.1 * y.1 * e (gOf t f) (x.2 ++ y.2))).sum)).sum := by
      simp only [expQ, List.map_flatMap, list_sum_flatMap]
      congr 1
      apply List.map_congr_left
      intro x hx
      have hxlen := hQ x hx
      simp only [List.map_map, Function.comp_def]
      have hswap_sum : ∀ (l₁ : List (R × List (Fin n))) (l₂ : List (R × W)) (F : (R × List (Fin n)) → (R × W) → R),
          (l₁.map (fun p => (l₂.map (fun y => F p y)).sum)).sum =
          (l₂.map (fun y => (l₁.map (fun p => F p y)).sum)).sum := by
        intro l₁ l₂ F
        induction l₁ with
        | nil =>
          simp only [List.map_nil, List.sum_nil]
          induction l₂ with
          | nil => rfl
          | cons y l₂ ih =>
            simp only [List.map_cons, List.sum_cons, ← ih]; grind
        | cons p l₁ ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          clear ih
          induction l₂ with
          | nil => simp; grind
          | cons y l₂ ih2 =>
            simp only [List.map_cons, List.sum_cons]
            grind
      rw [hswap_sum (expand x.2) Q]
      congr 1
      apply List.map_congr_left
      intro y hy
      have hylen := hQ y hy
      have hxy_len : (x.2 ++ y.2).length = x.2.length + y.2.length := List.length_append
      rw [h_e_eq (x.2 ++ y.2) (by omega)]
      rw [phiAt_append_expand f hf_perm x.2 y.2]
      have hexp : 2 * t - (x.2 ++ y.2).length = (t - x.2.length) + (t - y.2.length) := by omega
      rw [hexp, pow_two_add, ← list_sum_mul_left, ← list_sum_mul_left, List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro p _
      dsimp only [Function.comp_def]
      rw [← list_sum_mul_left, ← list_sum_mul_left, List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro q _
      dsimp only [Function.comp_def]
      grind
    rw [← hsum_eq]
    exact hpsd'
  have h_self : ∀ w : W, w.length ≤ t → e (gOf t f) w = e (gOf t f) (w ++ w) := by
    intro w hw
    have hww_len : (w ++ w).length = w.length + w.length := List.length_append
    rw [h_e_eq w (by omega), h_e_eq (w ++ w) (by omega)]
    rw [phiAt_self_append f hf_perm hf_sq w []]
    have hexp : 2 * t - w.length = (2 * t - (w ++ w).length) + w.length := by omega
    rw [hexp, pow_two_add]
    grind
  have h_nonneg : ∀ w : W, w.length ≤ t → 0 ≤ e (gOf t f) w := by
    intro w hw
    have h1 := h_psd [(1, w)] (by
      intro a ha
      rw [List.mem_singleton] at ha
      subst ha
      exact hw)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1
    rw [h_self w hw]
    have h2 : (1 : R) * (1 : R) * e (gOf t f) (w ++ w) + 0 + 0 = e (gOf t f) (w ++ w) := by grind
    rw [← h2]
    exact h1
  refine ⟨⟨h_perm, h_pos, h_idem, h_clause, h_psd⟩, h_gnil, h_e_eq, ?_⟩
  intro w hw
  exact ⟨h_nonneg w hw, h_self w hw⟩

-- Break test: if f [] = 0, then gOf t f [] = 0 (strict positivity 0 < f [] is tight).
theorem break_positivity_requires_f_nil_pos (t n : Nat) :
    ¬ ((0 : Int) < gOf (R := Int) t (fun _ : List (Fin n) => (0 : Int)) []) := by
  simp [gOf, boolAt_nil]

end SignedMomentTransfer

#print axioms SignedMomentTransfer.signed_moment_transfer_93ff51e7f706
#print axioms SignedMomentTransfer.break_positivity_requires_f_nil_pos
