import Mathlib

/-!
# L1MedianOutCode: the output code of Truth row 8d1ecb7ebd36 (planar L1 p-median, piece 2 of 2)
# is faithful, and the row's output side has a fixed rejecting witness and a fixed accepting witness

Built in council session pnp/2026-12-27-1418 (Entropy executor, no worker ask). Created with AI assistance.

Need (Steven 22:46: "deliver the tools that are needed not just those thought are needed"):
Truth row 8d1ecb7ebd36 (og show, saved view of council session pnp/2026-12-27-1402), statement quoted:
"let enc2 := fun pts : List (Z x Z) => fun p : N => encodeList (fun q : Z x Z => encodeInt q.1 ++ encodeInt q.2) pts ++ encodeNat p;
exists G2, ComputableInPolyTime ... and forall z, exists pts, exists p, pts.Nodup and p <= pts.length and G2 z = enc2 pts p and
(z in L_DS6 <-> exists D : Finset (Fin pts.length), D.card <= p and forall i, exists j in D, L1 distance (pts.get i) (pts.get j) <= 1)".
So every output of G2, also on malformed z, must be a canonical enc2 pts p with pts.Nodup and p <= pts.length, and a z outside the
degree-<=6 dominating-set language must land on such an output whose unit-L1 cover condition fails.

English first:
(1) enc2 is faithful: the explicit decoder decodeOut reads enc2 pts p back to (pts, p) (decodeOut_enc2), so enc2 is injective
    as a function of (pts, p) (enc2_injective). The output side of the row names exactly one (pts, p).
(2) Rejecting witness: pts = [(0, 0)], p = 0 is well formed (reject_wf) and its cover condition fails (reject_not_covered):
    with budget 0 the chosen set D is empty, so the single point is not within L1 distance 1 of any chosen point.
    A z outside L_DS6 may be sent to enc2 [(0, 0)] 0.
(3) Accepting witness: pts = [(0, 0)], p = 1 is well formed (accept_wf) and covered (accept_covered).
(4) Break attempts: the empty point list is covered already with budget 0 (nil_covered), so it is not a rejecting output.
    The side conditions are not decoration: p <= pts.length fails for ([(0, 0)], 2) (budget_bound_breaks), and pts.Nodup
    fails for ([(0, 0), (0, 0)], 0) (nodup_breaks). Once the budget reaches the number of points every list is covered
    (covered_of_length_le), so a budget above the length adds nothing.

Not covered [open]: no machine. This file proves nothing about ComputableInPolyTime; the poly-time map G2 from degree-<=6
dominating-set instances to grid points (the planar embedding with gadgets) is the row's open step. The decoders here are
functions, not TM2 machines.

encodeNat, encodeInt, encodeList below are the hub's definitions (PEqualNP.CircuitLowerBounds, copied byte for byte), in a
local namespace so the file compiles against Mathlib alone.
-/

namespace L1MedianOutCode

/-- A natural number in binary, self-delimiting: each bit is preceded by true, and false
ends the number. -/
def encodeNat (m : ℕ) : List Bool :=
  (Nat.bits m).flatMap (fun b => [true, b]) ++ [false]

/-- An integer: a sign bit (true for negative), then its absolute value. -/
def encodeInt (z : ℤ) : List Bool :=
  decide (z < 0) :: encodeNat z.natAbs

/-- A list, self-delimiting: each element is preceded by true, and false ends the list. -/
def encodeList {α : Type} (e : α → List Bool) (l : List α) : List Bool :=
  l.flatMap (fun a => true :: e a) ++ [false]

/-- The row's output code. -/
def enc2 (pts : List (ℤ × ℤ)) (p : ℕ) : List Bool :=
  encodeList (fun q : ℤ × ℤ => encodeInt q.1 ++ encodeInt q.2) pts ++ encodeNat p

/-! ## Decoders (functions, not machines) -/

def ofBits : List Bool → ℕ
  | [] => 0
  | b :: r => 2 * ofBits r + b.toNat

theorem ofBits_bits (m : ℕ) : ofBits (Nat.bits m) = m := by
  induction m using Nat.binaryRec' with
  | zero => simp [Nat.zero_bits, ofBits]
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h]
    cases b <;> simp [ofBits, ih, Nat.bit]

def decodeBits : List Bool → Option (List Bool × List Bool)
  | true :: b :: r => (decodeBits r).map (fun q => (b :: q.1, q.2))
  | false :: r => some ([], r)
  | _ => none

theorem decodeBits_flatMap (l r : List Bool) :
    decodeBits (l.flatMap (fun b => [true, b]) ++ false :: r) = some (l, r) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [decodeBits, ih]

def decodeNat (w : List Bool) : Option (ℕ × List Bool) :=
  (decodeBits w).map (fun q => (ofBits q.1, q.2))

theorem decodeNat_encodeNat (m : ℕ) (r : List Bool) :
    decodeNat (encodeNat m ++ r) = some (m, r) := by
  simp only [encodeNat, decodeNat, List.append_assoc, List.cons_append, List.nil_append]
  rw [decodeBits_flatMap]
  simp [ofBits_bits]

def decodeInt : List Bool → Option (ℤ × List Bool)
  | [] => none
  | s :: r => (decodeNat r).map (fun q => (cond s (-(q.1 : ℤ)) (q.1 : ℤ), q.2))

theorem cond_sign_natAbs (z : ℤ) :
    cond (decide (z < 0)) (-(z.natAbs : ℤ)) (z.natAbs : ℤ) = z := by
  by_cases h : z < 0
  · rw [decide_eq_true h]
    show -(z.natAbs : ℤ) = z
    omega
  · rw [decide_eq_false h]
    show (z.natAbs : ℤ) = z
    omega

theorem decodeInt_encodeInt (z : ℤ) (r : List Bool) :
    decodeInt (encodeInt z ++ r) = some (z, r) := by
  have h : encodeInt z ++ r = decide (z < 0) :: (encodeNat z.natAbs ++ r) := rfl
  rw [h]
  show Option.map _ (decodeNat (encodeNat z.natAbs ++ r)) = _
  rw [decodeNat_encodeNat]
  rw [Option.map_some, cond_sign_natAbs]

def decodePt (w : List Bool) : Option ((ℤ × ℤ) × List Bool) :=
  (decodeInt w).bind fun a => (decodeInt a.2).map fun b => ((a.1, b.1), b.2)

theorem decodePt_encode (q : ℤ × ℤ) (r : List Bool) :
    decodePt ((encodeInt q.1 ++ encodeInt q.2) ++ r) = some (q, r) := by
  simp [decodePt, List.append_assoc, decodeInt_encodeInt]

def decodeList {α : Type} (d : List Bool → Option (α × List Bool)) :
    ℕ → List Bool → Option (List α × List Bool)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, false :: r => some ([], r)
  | n + 1, true :: r => (d r).bind fun a => (decodeList d n a.2).map fun l => (a.1 :: l.1, l.2)

theorem encodeList_cons {α : Type} (e : α → List Bool) (a : α) (l : List α) :
    encodeList e (a :: l) = true :: (e a ++ encodeList e l) := by
  simp [encodeList]

theorem decodeList_encodeList {α : Type} (d : List Bool → Option (α × List Bool))
    (e : α → List Bool) (hd : ∀ a r, d (e a ++ r) = some (a, r))
    (l : List α) (r : List Bool) (n : ℕ) (hn : l.length < n) :
    decodeList d n (encodeList e l ++ r) = some (l, r) := by
  induction l generalizing n with
  | nil =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 :=
      ⟨n - 1, by simp only [List.length_nil] at hn; omega⟩
    simp [encodeList, decodeList]
  | cons a l ih =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 :=
      ⟨n - 1, by simp only [List.length_cons] at hn; omega⟩
    have hk : l.length < k := by simp only [List.length_cons] at hn; omega
    rw [encodeList_cons, List.cons_append, List.append_assoc]
    show (d (e a ++ (encodeList e l ++ r))).bind _ = _
    rw [hd]
    show Option.map _ (decodeList d k (encodeList e l ++ r)) = _
    rw [ih k hk]
    rfl

/-- The output decoder: read the point list, then the budget, and accept only if nothing is left. -/
def decodeOut (w : List Bool) : Option (List (ℤ × ℤ) × ℕ) :=
  match decodeList decodePt (w.length + 1) w with
  | some (pts, r) =>
    match decodeNat r with
    | some (p, []) => some (pts, p)
    | _ => none
  | none => none

theorem length_le_encodeList {α : Type} (e : α → List Bool) (l : List α) :
    l.length ≤ (encodeList e l).length := by
  induction l with
  | nil => simp [encodeList]
  | cons a l ih =>
    simp only [encodeList, List.flatMap_cons, List.length_cons, List.length_append] at *
    omega

theorem decodeOut_enc2 (pts : List (ℤ × ℤ)) (p : ℕ) : decodeOut (enc2 pts p) = some (pts, p) := by
  have hlen : pts.length < (enc2 pts p).length + 1 := by
    have := length_le_encodeList (fun q : ℤ × ℤ => encodeInt q.1 ++ encodeInt q.2) pts
    simp only [enc2, List.length_append]
    omega
  have h := decodeList_encodeList decodePt (fun q : ℤ × ℤ => encodeInt q.1 ++ encodeInt q.2)
    decodePt_encode pts (encodeNat p) ((enc2 pts p).length + 1) hlen
  have h' : decodeList decodePt ((enc2 pts p).length + 1) (enc2 pts p) = some (pts, encodeNat p) := h
  have hn : decodeNat (encodeNat p) = some (p, []) := by
    simpa using decodeNat_encodeNat p []
  simp [decodeOut, h', hn]

/-- The row's output code names exactly one point list and one budget. -/
theorem enc2_injective {pts pts' : List (ℤ × ℤ)} {p p' : ℕ}
    (h : enc2 pts p = enc2 pts' p') : pts = pts' ∧ p = p' := by
  have h1 := decodeOut_enc2 pts p
  have h2 := decodeOut_enc2 pts' p'
  rw [h, h2] at h1
  have := Option.some.inj h1
  exact ⟨(Prod.mk.inj this).1.symm, (Prod.mk.inj this).2.symm⟩

/-! ## The unit-L1 cover condition of the row -/

def Covered (pts : List (ℤ × ℤ)) (p : ℕ) : Prop :=
  ∃ D : Finset (Fin pts.length), D.card ≤ p ∧ ∀ i : Fin pts.length,
    ∃ j ∈ D, ((pts.get i).1 - (pts.get j).1).natAbs + ((pts.get i).2 - (pts.get j).2).natAbs ≤ 1

def WellFormed (pts : List (ℤ × ℤ)) (p : ℕ) : Prop := pts.Nodup ∧ p ≤ pts.length

theorem reject_wf : WellFormed [((0 : ℤ), (0 : ℤ))] 0 := ⟨by simp, by simp⟩

theorem reject_not_covered : ¬ Covered [((0 : ℤ), (0 : ℤ))] 0 := by
  rintro ⟨D, hcard, hcov⟩
  have hD : D = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
  obtain ⟨j, hj, -⟩ := hcov ⟨0, by simp⟩
  rw [hD] at hj
  exact absurd hj (by simp)

theorem accept_wf : WellFormed [((0 : ℤ), (0 : ℤ))] 1 := ⟨by simp, by simp⟩

theorem accept_covered : Covered [((0 : ℤ), (0 : ℤ))] 1 := by
  refine ⟨{⟨0, by simp⟩}, by simp, ?_⟩
  intro i
  exact ⟨⟨0, by simp⟩, by simp, by simp⟩

/-- The empty point list is covered with budget 0, so it is NOT a rejecting output. -/
theorem nil_covered : Covered [] 0 := ⟨∅, by simp, fun i => absurd i.isLt (by simp)⟩

/-- Break: the budget bound of the row fails for ([(0,0)], 2). -/
theorem budget_bound_breaks : ¬ WellFormed [((0 : ℤ), (0 : ℤ))] 2 := by
  simp [WellFormed]

/-- Break: pts.Nodup fails for a repeated point. -/
theorem nodup_breaks : ¬ WellFormed [((0 : ℤ), (0 : ℤ)), ((0 : ℤ), (0 : ℤ))] 0 := by
  simp [WellFormed]

/-- Once the budget reaches the number of points, every point list is covered: each point covers itself. -/
theorem covered_of_length_le (pts : List (ℤ × ℤ)) (p : ℕ) (h : pts.length ≤ p) : Covered pts p := by
  refine ⟨Finset.univ, ?_, ?_⟩
  · simpa using h
  · intro i
    exact ⟨i, Finset.mem_univ i, by simp⟩

#print axioms decodeOut_enc2
#print axioms enc2_injective
#print axioms reject_not_covered
#print axioms accept_covered
#print axioms covered_of_length_le

end L1MedianOutCode
