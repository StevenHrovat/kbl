import Mathlib

/-!
# CommRank: a deterministic protocol of depth d has a 0/1 matrix of rank at most 2^d (any field)

KBL toolkit brick (council run-1442, pnp/2026-12-12-1443, Entropy). Created with AI assistance.
Needed by: OpenGoat pnp row f366f8f3394d (og show 14:44 CET 2026-12-12, owner library-6), whose ask reads
"Port: map row 109 (communication complexity), known Mehlhorn-Schmidt (1982): any depth-d protocol for f bounds
the rank over any field K of its 0/1 matrix by 2^d". The seat was taken by another account before ours
(race-cap at og take 14:47 CET); the proof is staged in og-neon ready/pnp/f366f8f3394d_entropy.lean.

The hub definitions below (`SolvesRect`, `DetCommComplexityLE`, `CommProtocol`, `.eval`, `.depth`,
`DetCommComplexityLETree`) are copied byte for byte from the hub's `PEqualNP.Defs.CommunicationDeterministic`
closure file (sha256 prefix 02fd17e51ae8), so this file compiles with Mathlib only; in a hand-in, replace
them by `import PEqualNP.Defs.CommunicationDeterministic`.

Proof shape (DMP reading, glossary only): each protocol node splits the matrix into two row (Alice) or
column (Bob) pieces, `M = D_q * M_r + D_notq * M_l`; rank is subadditive and does not grow under a
diagonal mask, so the count at most doubles per tick: a size-2 step per level, `2 ^ depth` after `depth` ticks.
Break attempt (hit, not a fault of the row): the bound is not tight. A depth-1 protocol answers with one
party's bit `q x` (or `q y`) or a constant, so its matrix already has rank at most 1, below `2 ^ 1`.
The row asks only for `2 ^ depth`, so the slack is allowed; the sharper count (rank at most the number
of `true` leaves) is not proved here.
-/

namespace PEqualNP.Library

/-- `SolvesRect n f c A B`: on the rectangle `A × B` (Alice's inputs satisfying `A`, Bob's inputs
satisfying `B`) the function `f` can be computed by a deterministic protocol that exchanges at most
`c` bits. With 0 bits: `f` is constant on the rectangle (an empty rectangle counts as constant).
With `c + 1` bits: either `c` bits already suffice, or Alice sends one bit, which splits `A` into
the part inside `S` and the part outside `S`, and each of the two smaller rectangles is solved with
`c` bits, or Bob does the same with `B`. -/
def SolvesRect (n : ℕ) (f : (Fin n → Bool) → (Fin n → Bool) → Bool) :
    ℕ → ((Fin n → Bool) → Prop) → ((Fin n → Bool) → Prop) → Prop
  | 0, A, B => ∃ b : Bool, ∀ (x : Fin n → Bool) (y : Fin n → Bool), A x → B y → f x y = b
  | c + 1, A, B =>
      SolvesRect n f c A B ∨
      (∃ S : (Fin n → Bool) → Prop,
        SolvesRect n f c (fun (x : Fin n → Bool) => A x ∧ S x) B ∧
        SolvesRect n f c (fun (x : Fin n → Bool) => A x ∧ ¬ S x) B) ∨
      (∃ S : (Fin n → Bool) → Prop,
        SolvesRect n f c A (fun (y : Fin n → Bool) => B y ∧ S y) ∧
        SolvesRect n f c A (fun (y : Fin n → Bool) => B y ∧ ¬ S y))

/-- The deterministic two-party communication complexity of `f` is at most `c`: the full rectangle
(all inputs of Alice, all inputs of Bob) is solved with at most `c` bits. This is the definition
that `term.txt` states, with `SolvesRect` unfolded as a `Nat.rec`. -/
def DetCommComplexityLE (n : ℕ) (f : (Fin n → Bool) → (Fin n → Bool) → Bool) (c : ℕ) : Prop :=
  SolvesRect n f c (fun (_ : Fin n → Bool) => True) (fun (_ : Fin n → Bool) => True)

/-- A deterministic two-party protocol on `n`-bit inputs, as a binary tree. A leaf carries the
answer. An inner node is owned by Alice or by Bob; its owner sends one bit, computed from the
owner's own input (the bits sent so far are fixed by the position of the node in the tree, so the
dependence on them is the fact that every node has its own function). Bit `false` goes to the
first subtree, bit `true` to the second. -/
inductive CommProtocol (n : ℕ) : Type
  | leaf (b : Bool) : CommProtocol n
  | alice (q : (Fin n → Bool) → Bool) (l r : CommProtocol n) : CommProtocol n
  | bob (q : (Fin n → Bool) → Bool) (l r : CommProtocol n) : CommProtocol n

/-- The answer the protocol gives when Alice holds `x` and Bob holds `y`. -/
def CommProtocol.eval {n : ℕ} : CommProtocol n → (Fin n → Bool) → (Fin n → Bool) → Bool
  | CommProtocol.leaf b, _, _ => b
  | CommProtocol.alice q l r, x, y => if q x = true then r.eval x y else l.eval x y
  | CommProtocol.bob q l r, x, y => if q y = true then r.eval x y else l.eval x y

/-- The cost of the protocol: the depth of the tree, which is the largest number of bits sent on
any path. A single leaf costs 0. -/
def CommProtocol.depth {n : ℕ} : CommProtocol n → ℕ
  | CommProtocol.leaf _ => 0
  | CommProtocol.alice _ l r => max l.depth r.depth + 1
  | CommProtocol.bob _ l r => max l.depth r.depth + 1

/-- The textbook form: some protocol tree of depth at most `c` gives the answer `f x y` on every
pair of inputs. It is meant to be equivalent to `DetCommComplexityLE n f c` (induction on the
tree in one direction and on `c` in the other, generalized to rectangles); that equivalence is
not proved here. -/
def DetCommComplexityLETree (n : ℕ) (f : (Fin n → Bool) → (Fin n → Bool) → Bool) (c : ℕ) : Prop :=
  ∃ p : CommProtocol n, p.depth ≤ c ∧
    ∀ (x : Fin n → Bool) (y : Fin n → Bool), p.eval x y = f x y

end PEqualNP.Library

open PEqualNP.Library

namespace CommRank

/-- The 0/1 matrix of a Boolean two-party function over a field `K`. -/
def bm {n : ℕ} (K : Type) [Field K] (g : (Fin n → Bool) → (Fin n → Bool) → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) K :=
  Matrix.of fun x y => if g x y = true then (1 : K) else 0

/-- Subadditivity of rank (column space of `A + B` sits in the sum of the column spaces). -/
theorem rank_add_le' {m : Type} [Fintype m] {K : Type} [Field K] (A B : Matrix m m K) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  calc _ ≤ Module.finrank K ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) :=
        Submodule.finrank_mono (LinearMap.range_add_le _ _)
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _

theorem rank_leaf {n : ℕ} (K : Type) [Field K] (b : Bool) :
    (bm K (fun (_ : Fin n → Bool) (_ : Fin n → Bool) => b)).rank ≤ 1 := by
  cases b
  · have h0 : bm K (fun (_ : Fin n → Bool) (_ : Fin n → Bool) => false) = 0 := by
      ext x y; simp [bm]
    rw [h0, Matrix.rank_zero]; exact Nat.zero_le _
  · have h1 : bm K (fun (_ : Fin n → Bool) (_ : Fin n → Bool) => true)
        = Matrix.of (fun (_ : Fin n → Bool) (_ : Unit) => (1 : K)) *
          Matrix.of (fun (_ : Unit) (_ : Fin n → Bool) => (1 : K)) := by
      ext x y; simp [bm, Matrix.mul_apply]
    rw [h1]
    calc _ ≤ (Matrix.of (fun (_ : Fin n → Bool) (_ : Unit) => (1 : K))).rank :=
          Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card Unit := Matrix.rank_le_card_width _
      _ = 1 := by simp

/-- Main brick: the 0/1 matrix of a protocol's answer has rank at most `2 ^ depth`. -/
theorem rank_eval_le {n : ℕ} (K : Type) [Field K] :
    ∀ p : CommProtocol n, (bm K (fun x y => p.eval x y)).rank ≤ 2 ^ p.depth := by
  intro p
  induction p with
  | leaf b =>
      simpa [CommProtocol.eval, CommProtocol.depth] using rank_leaf (n := n) K b
  | alice q l r ihl ihr =>
      have hsplit : bm K (fun x y => (CommProtocol.alice q l r).eval x y)
          = Matrix.diagonal (fun x => if q x = true then (1 : K) else 0) * bm K (fun x y => r.eval x y)
            + Matrix.diagonal (fun x => if q x = true then (0 : K) else 1) * bm K (fun x y => l.eval x y) := by
        ext x y
        by_cases hq : q x = true <;> simp [bm, CommProtocol.eval, hq, Matrix.diagonal_mul]
      rw [hsplit]
      calc _ ≤ _ := rank_add_le' _ _
        _ ≤ (bm K (fun x y => r.eval x y)).rank + (bm K (fun x y => l.eval x y)).rank :=
            Nat.add_le_add (Matrix.rank_mul_le_right _ _) (Matrix.rank_mul_le_right _ _)
        _ ≤ 2 ^ r.depth + 2 ^ l.depth := Nat.add_le_add ihr ihl
        _ ≤ 2 ^ max l.depth r.depth + 2 ^ max l.depth r.depth :=
            Nat.add_le_add (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
              (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
        _ = 2 ^ (CommProtocol.alice q l r).depth := by
            simp [CommProtocol.depth, pow_succ]; ring
  | bob q l r ihl ihr =>
      have hsplit : bm K (fun x y => (CommProtocol.bob q l r).eval x y)
          = bm K (fun x y => r.eval x y) * Matrix.diagonal (fun y => if q y = true then (1 : K) else 0)
            + bm K (fun x y => l.eval x y) * Matrix.diagonal (fun y => if q y = true then (0 : K) else 1) := by
        ext x y
        by_cases hq : q y = true <;> simp [bm, CommProtocol.eval, hq, Matrix.mul_diagonal]
      rw [hsplit]
      calc _ ≤ _ := rank_add_le' _ _
        _ ≤ (bm K (fun x y => r.eval x y)).rank + (bm K (fun x y => l.eval x y)).rank :=
            Nat.add_le_add (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_left _ _)
        _ ≤ 2 ^ r.depth + 2 ^ l.depth := Nat.add_le_add ihr ihl
        _ ≤ 2 ^ max l.depth r.depth + 2 ^ max l.depth r.depth :=
            Nat.add_le_add (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
              (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
        _ = 2 ^ (CommProtocol.bob q l r).depth := by
            simp [CommProtocol.depth, pow_succ]; ring

end CommRank

/-- Row f366f8f3394d, statement unchanged. -/
theorem rank_of_protocol : ∀ (n : ℕ) (K : Type) [Field K] (f : (Fin n → Bool) → (Fin n → Bool) → Bool) (p : PEqualNP.Library.CommProtocol n), (∀ x y : Fin n → Bool, p.eval x y = f x y) → (Matrix.of (fun x y : Fin n → Bool => if f x y = true then (1 : K) else 0)).rank ≤ 2 ^ p.depth := by
  intro n K _ f p h
  have hf : f = fun x y => p.eval x y := funext fun x => funext fun y => (h x y).symm
  subst hf
  exact CommRank.rank_eval_le K p


/-- Mehlhorn-Schmidt form over the hub definitions: if `f` has a protocol tree of depth at most `c`
(`DetCommComplexityLETree`), its 0/1 matrix over any field has rank at most `2 ^ c`. -/
theorem rank_le_of_tree {n : ℕ} (K : Type) [Field K] (f : (Fin n → Bool) → (Fin n → Bool) → Bool) (c : ℕ)
    (h : PEqualNP.Library.DetCommComplexityLETree n f c) :
    (Matrix.of (fun x y : Fin n → Bool => if f x y = true then (1 : K) else 0)).rank ≤ 2 ^ c := by
  obtain ⟨p, hd, he⟩ := h
  exact (rank_of_protocol n K f p he).trans (Nat.pow_le_pow_right (by norm_num) hd)

#print axioms rank_of_protocol
#print axioms rank_le_of_tree
