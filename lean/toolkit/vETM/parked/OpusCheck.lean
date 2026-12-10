import Mathlib

/-!
# VETM.Codes: the pure decoder layer for the hub's self-delimiting codes

Decoders for `encodeNat`, `encodeInt`, `encodeList` with encode-then-decode round trips,
injectivity, the CNF instance, and code lengths. No Turing machines.
Drafted by Opus, checked by Moin. NOT compiled at drafting time (no Lean/Mathlib access).
-/

namespace VETM.Codes

/-! ## Hub definitions
Copied byte for byte (bodies unchanged) from hub `PEqualNP/Defs/CircuitLowerBounds.lean`
(pnp closure 695e454d3e42), lines 162-174. -/

/-- A natural number in binary, self-delimiting: each bit is preceded by `true`, and `false`
ends the number. -/
def encodeNat (m : ℕ) : List Bool :=
  (Nat.bits m).flatMap (fun b => [true, b]) ++ [false]

/-- An integer: a sign bit (`true` for negative), then its absolute value. -/
def encodeInt (z : ℤ) : List Bool :=
  decide (z < 0) :: encodeNat z.natAbs

/-- A list, self-delimiting: each element is preceded by `true`, and `false` ends the list. -/
def encodeList {α : Type} (e : α → List Bool) (l : List α) : List Bool :=
  l.flatMap (fun a => true :: e a) ++ [false]

/-! ## Isolated Mathlib facts (the only places that use `Nat.bits` lemma names) -/

/-- The binary digit list of zero is empty.
drafted by Opus, checked by Moin. -/
theorem bits_zero' : Nat.bits 0 = [] := by
  first
  | exact Nat.zero_bits  -- recalled: Nat.zero_bits
  | simp

/-- A nonzero number's binary digits are its low bit followed by the digits of its half.
drafted by Opus, checked by Moin. -/
theorem bits_rec (m : ℕ) (h : m ≠ 0) :
    Nat.bits m = decide (m % 2 = 1) :: Nat.bits (m / 2) := by
  by_cases h2 : m % 2 = 1
  · have e : Nat.bits m = Nat.bits (2 * (m / 2) + 1) := congrArg Nat.bits (by omega)
    rw [e, decide_eq_true h2]
    first
    | exact Nat.bit1_bits (m / 2)  -- recalled: Nat.bit1_bits (n) : (2 * n + 1).bits = true :: n.bits
    | exact Nat.bits_append_bit (m / 2) true (fun _ => rfl)  -- recalled: Nat.bits_append_bit
    | simp
  · have hk : m / 2 ≠ 0 := by omega
    have e : Nat.bits m = Nat.bits (2 * (m / 2)) := congrArg Nat.bits (by omega)
    rw [e, decide_eq_false h2]
    first
    | exact Nat.bit0_bits (m / 2) hk  -- recalled: Nat.bit0_bits (n) (hn : n ≠ 0)
    | exact Nat.bits_append_bit (m / 2) false (fun h0 => absurd h0 hk)  -- recalled
    | simp [hk]

/-! ## Helpers -/

/-- A property that holds at zero and passes from `m / 2` to every nonzero `m` holds everywhere.
drafted by Opus, checked by Moin. -/
theorem halving_induction {P : ℕ → Prop} (h0 : P 0)
    (hs : ∀ m, m ≠ 0 → P (m / 2) → P m) (m : ℕ) : P m := by
  suffices H : ∀ k n, n ≤ k → P n from H m m (Nat.le_refl m)
  intro k
  induction k with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by omega
    subst hn0
    exact h0
  | succ k ih =>
    intro n hn
    by_cases hn0 : n = 0
    · subst hn0
      exact h0
    · exact hs n hn0 (ih (n / 2) (by omega))

/-- The code of the empty list is the single closing bit.
drafted by Opus, checked by Moin. -/
theorem encodeList_nil {α : Type} (e : α → List Bool) : encodeList e [] = [false] := by
  first
  | rfl
  | simp [encodeList]

/-- The code of `a :: l` is a `true`, the code of `a`, then the code of `l`.
drafted by Opus, checked by Moin. -/
theorem encodeList_cons {α : Type} (e : α → List Bool) (a : α) (l : List α) :
    encodeList e (a :: l) = true :: (e a ++ encodeList e l) := by
  simp [encodeList]

/-! ## O1: natural numbers -/

/-- Reads pairs `true, b` until a `false`; returns the bits read and the rest. -/
def decodeBits : List Bool → Option (List Bool × List Bool)
  | [] => none
  | false :: r => some ([], r)
  | [true] => none
  | true :: b :: r => (decodeBits r).map (fun p => (b :: p.1, p.2))

/-- Rebuilds a number from its bits, least significant first (the step `2 * n + b` is
`Nat.bit b n`). -/
def ofBits (l : List Bool) : ℕ :=
  l.foldr (fun b n => 2 * n + b.toNat) 0

/-- Decoder for `encodeNat`. -/
def decodeNat (w : List Bool) : Option (ℕ × List Bool) :=
  (decodeBits w).map (fun p => (ofBits p.1, p.2))

/-- Reading the pair-coded bits followed by `false` returns exactly those bits and the rest.
drafted by Opus, checked by Moin.
Pattern: decode-after-encode by list induction, as in `Witness.decode_encode`
(Steven Hrovat, GUID/DMP, Cmb.lean; named in the reuse table, source not opened here). -/
theorem decodeBits_flatMap (l r : List Bool) :
    decodeBits (l.flatMap (fun b => [true, b]) ++ false :: r) = some (l, r) := by
  induction l with
  | nil =>
    first
    | rfl
    | simp [decodeBits]
  | cons b l ih =>
    first
    | (show Option.map _ (decodeBits (l.flatMap (fun b => [true, b]) ++ false :: r)) = _
       rw [ih]
       rfl)
    | simp [decodeBits, ih]

/-- Rebuilding from `b :: l` doubles the value of `l` and adds `b`.
drafted by Opus, checked by Moin. -/
theorem ofBits_cons (b : Bool) (l : List Bool) : ofBits (b :: l) = 2 * ofBits l + b.toNat :=
  rfl

/-- Rebuilding a number from its own binary digits gives the number back.
drafted by Opus, checked by Moin. -/
theorem ofBits_bits (m : ℕ) : ofBits (Nat.bits m) = m := by
  refine halving_induction (P := fun m => ofBits (Nat.bits m) = m) ?_ ?_ m
  · rw [bits_zero']
    rfl
  · intro n hn ih
    rw [bits_rec n hn, ofBits_cons, ih]
    by_cases h : n % 2 = 1
    · rw [decide_eq_true h]
      show 2 * (n / 2) + 1 = n
      omega
    · rw [decide_eq_false h]
      show 2 * (n / 2) + 0 = n
      omega

/-- Decoding the code of `m` followed by any rest returns `m` and that rest.
drafted by Opus, checked by Moin. -/
theorem decodeNat_encodeNat (m : ℕ) (r : List Bool) :
    decodeNat (encodeNat m ++ r) = some (m, r) := by
  have h : encodeNat m ++ r = (Nat.bits m).flatMap (fun b => [true, b]) ++ false :: r := by
    rw [encodeNat, List.append_assoc, List.singleton_append]  -- recalled: List.singleton_append
  rw [h, decodeNat, decodeBits_flatMap]
  show some (ofBits (Nat.bits m), r) = some (m, r)
  rw [ofBits_bits]

/-! ## O2: integers -/

/-- Decoder for `encodeInt`: a sign bit, then the absolute value. -/
def decodeInt : List Bool → Option (ℤ × List Bool)
  | [] => none
  | s :: r => (decodeNat r).map (fun p => (cond s (-(p.1 : ℤ)) (p.1 : ℤ), p.2))

/-- Putting the sign of `z` back on its absolute value gives `z`, including `z = 0`.
drafted by Opus, checked by Moin. -/
theorem cond_sign_natAbs (z : ℤ) :
    cond (decide (z < 0)) (-(z.natAbs : ℤ)) (z.natAbs : ℤ) = z := by
  by_cases h : z < 0
  · rw [decide_eq_true h]
    show -(z.natAbs : ℤ) = z
    rcases Int.natAbs_eq z with h1 | h1 <;> omega  -- recalled: Int.natAbs_eq
  · rw [decide_eq_false h]
    show (z.natAbs : ℤ) = z
    rcases Int.natAbs_eq z with h1 | h1 <;> omega

/-- Decoding the code of `z` followed by any rest returns `z` and that rest.
drafted by Opus, checked by Moin. -/
theorem decodeInt_encodeInt (z : ℤ) (r : List Bool) :
    decodeInt (encodeInt z ++ r) = some (z, r) := by
  have h : encodeInt z ++ r = decide (z < 0) :: (encodeNat z.natAbs ++ r) := rfl
  rw [h]
  show Option.map _ (decodeNat (encodeNat z.natAbs ++ r)) = _
  rw [decodeNat_encodeNat]
  show some (cond (decide (z < 0)) (-(z.natAbs : ℤ)) (z.natAbs : ℤ), r) = some (z, r)
  rw [cond_sign_natAbs]

/-! ## O3: lists -/

/-- Generic decoder for `encodeList`, structural in the fuel; one fuel unit per element read. -/
def decodeList {α : Type} (d : List Bool → Option (α × List Bool)) :
    ℕ → List Bool → Option (List α × List Bool)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, false :: r => some ([], r)
  | n + 1, true :: r =>
    (d r).bind fun p => (decodeList d n p.2).map fun q => (p.1 :: q.1, q.2)

/-- With any fuel above the list length, decoding the code of `l` plus a rest returns `l` and
the rest.
drafted by Opus, checked by Moin.
Pattern: list induction as in `Witness.decode_encode` (Steven Hrovat, GUID/DMP, Cmb.lean;
named in the reuse table, source not opened here). -/
theorem decodeList_encodeList {α : Type} (d : List Bool → Option (α × List Bool))
    (e : α → List Bool) (hd : ∀ a r, d (e a ++ r) = some (a, r))
    (l : List α) (r : List Bool) (n : ℕ) (hn : l.length < n) :
    decodeList d n (encodeList e l ++ r) = some (l, r) := by
  induction l generalizing n with
  | nil =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 :=
      ⟨n - 1, by simp only [List.length_nil] at hn; omega⟩
    first
    | rfl
    | simp [encodeList, decodeList]
  | cons a l ih =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 :=
      ⟨n - 1, by simp only [List.length_cons] at hn; omega⟩
    have hk : l.length < k := by simp only [List.length_cons] at hn; omega
    rw [encodeList_cons, List.cons_append, List.append_assoc]
    first
    | simp [decodeList, hd, ih k hk]
    | (show (d (e a ++ (encodeList e l ++ r))).bind _ = _
       rw [hd]
       show Option.map _ (decodeList d k (encodeList e l ++ r)) = _
       rw [ih k hk] <;> rfl)

/-- The list decoder with fuel set to the input length. -/
def decodeListL {α : Type} (d : List Bool → Option (α × List Bool)) (w : List Bool) :
    Option (List α × List Bool) :=
  decodeList d w.length w

/-- A list's code is longer than the list (each element costs at least its `true`).
drafted by Opus, checked by Moin. -/
theorem length_lt_encodeList {α : Type} (e : α → List Bool) (l : List α) :
    l.length < (encodeList e l).length := by
  induction l with
  | nil => rw [encodeList_nil]; exact Nat.zero_lt_one
  | cons a l ih =>
    simp only [encodeList_cons, List.length_cons, List.length_append] <;> omega

/-- With fuel equal to the input length, decoding the code of `l` plus a rest returns `l`
and the rest.
drafted by Opus, checked by Moin. -/
theorem decodeListL_encodeList {α : Type} (d : List Bool → Option (α × List Bool))
    (e : α → List Bool) (hd : ∀ a r, d (e a ++ r) = some (a, r))
    (l : List α) (r : List Bool) :
    decodeListL d (encodeList e l ++ r) = some (l, r) := by
  have h1 := length_lt_encodeList e l
  exact decodeList_encodeList d e hd l r _ (by rw [List.length_append]; omega)

/-! ## O4: CNF instance and injectivity -/

/-- Decoding the hub's CNF code `encodeList (encodeList encodeInt) F` plus a rest returns `F`
and the rest.
drafted by Opus, checked by Moin. -/
theorem decodeCNF_encodeCNF (F : List (List ℤ)) (r : List Bool) :
    decodeListL (decodeListL decodeInt) (encodeList (encodeList encodeInt) F ++ r)
      = some (F, r) :=
  decodeListL_encodeList _ _
    (fun c r' => decodeListL_encodeList _ _ decodeInt_encodeInt c r') F r

/-- Decoding exactly the hub's CNF code returns `F` with nothing left over.
drafted by Opus, checked by Moin. -/
theorem decodeCNF_encodeCNF_nil (F : List (List ℤ)) :
    decodeListL (decodeListL decodeInt) (encodeList (encodeList encodeInt) F)
      = some (F, []) := by
  have h := decodeCNF_encodeCNF F []
  rwa [List.append_nil] at h

/-- Any encoder with a prefix-reading decoder is injective.
drafted by Opus, checked by Moin. -/
theorem injective_of_decode {α : Type} {e : α → List Bool}
    {d : List Bool → Option (α × List Bool)}
    (hd : ∀ a r, d (e a ++ r) = some (a, r)) : Function.Injective e := by
  intro a b h
  have h1 := hd a []
  rw [h, hd b []] at h1
  injection h1 with h2
  injection h2 with h3
  exact h3.symm

/-- Different natural numbers have different codes.
drafted by Opus, checked by Moin. -/
theorem encodeNat_injective : Function.Injective encodeNat :=
  injective_of_decode decodeNat_encodeNat

/-- Different integers have different codes.
drafted by Opus, checked by Moin. -/
theorem encodeInt_injective : Function.Injective encodeInt :=
  injective_of_decode decodeInt_encodeInt

/-- If the element code has a prefix-reading decoder, different lists have different codes.
drafted by Opus, checked by Moin. -/
theorem encodeList_injective {α : Type} {e : α → List Bool}
    {d : List Bool → Option (α × List Bool)}
    (hd : ∀ a r, d (e a ++ r) = some (a, r)) : Function.Injective (encodeList e) :=
  injective_of_decode (decodeListL_encodeList d e hd)

/-- Different CNFs have different hub codes.
drafted by Opus, checked by Moin. -/
theorem encodeCNF_injective : Function.Injective (encodeList (encodeList encodeInt)) :=
  encodeList_injective (decodeListL_encodeList _ _ decodeInt_encodeInt)

/-! ## O5: lengths -/

/-- Pair-coding a bit list doubles its length.
drafted by Opus, checked by Moin. -/
theorem length_flatMap_pairs (l : List Bool) :
    (l.flatMap (fun b => [true, b])).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    show ([true, b] ++ l.flatMap (fun b => [true, b])).length = 2 * (l.length + 1)
    simp only [List.length_append, List.length_cons, List.length_nil, ih] <;> omega

/-- The code of `m` has two symbols per binary digit plus the closing bit.
drafted by Opus, checked by Moin. -/
theorem length_encodeNat (m : ℕ) : (encodeNat m).length = 2 * (Nat.bits m).length + 1 := by
  simp only [encodeNat, List.length_append, length_flatMap_pairs, List.length_cons,
    List.length_nil] <;> omega

/-- A list code's length is the sum over elements of (element code length + 1), plus 1.
drafted by Opus, checked by Moin. -/
theorem length_encodeList {α : Type} (e : α → List Bool) (l : List α) :
    (encodeList e l).length = (l.map (fun a => (e a).length + 1)).sum + 1 := by
  induction l with
  | nil => rw [encodeList_nil]; rfl
  | cons a l ih =>
    simp only [encodeList_cons, List.length_cons, List.length_append, List.map_cons,
      List.sum_cons, ih] <;> omega

/-- A number has at most as many binary digits as its value.
drafted by Opus, checked by Moin. -/
theorem length_bits_le (m : ℕ) : (Nat.bits m).length ≤ m := by
  refine halving_induction (P := fun m => (Nat.bits m).length ≤ m) ?_ ?_ m
  · rw [bits_zero']
    exact Nat.le_refl 0
  · intro n hn ih
    rw [bits_rec n hn, List.length_cons]
    omega

/-- A nonzero number's digit count is logarithmic: two to that count is at most twice it.
drafted by Opus, checked by Moin. -/
theorem two_pow_length_bits_le (m : ℕ) (hm : m ≠ 0) : 2 ^ (Nat.bits m).length ≤ 2 * m := by
  refine halving_induction
    (P := fun m => m ≠ 0 → 2 ^ (Nat.bits m).length ≤ 2 * m) ?_ ?_ m hm
  · intro h
    exact absurd rfl h
  · intro n hn ih _
    rw [bits_rec n hn, List.length_cons, Nat.pow_succ]  -- recalled: Nat.pow_succ
    by_cases hk : n / 2 = 0
    · rw [hk, bits_zero']
      show 1 * 2 ≤ 2 * n
      omega
    · have := ih hk
      omega

/-! ## P1: generic code-membership checker -/

/-- Accepts `w` exactly when it decodes to a list `l` with nothing left over, `P l` holds, and
re-encoding `l` gives `w` back (the decoders accept non-canonical codes such as the sign bit
`true` with value 0, so the re-encode comparison is needed).
drafted by Opus, checked by Moin. -/
def codeCheck {α : Type} (d : List Bool → Option (α × List Bool)) (e : α → List Bool)
    (P : List α → Prop) [DecidablePred P] (w : List Bool) : Bool :=
  match decodeListL d w with
  | some p => decide (p.2 = [] ∧ P p.1 ∧ encodeList e p.1 = w)
  | none => false

/-- The checker accepts exactly the codes of lists satisfying `P`.
drafted by Opus, checked by Moin. -/
theorem codeCheck_iff {α : Type} {d : List Bool → Option (α × List Bool)}
    {e : α → List Bool} (hd : ∀ a r, d (e a ++ r) = some (a, r))
    (P : List α → Prop) [DecidablePred P] (w : List Bool) :
    codeCheck d e P w = true ↔ ∃ l, w = encodeList e l ∧ P l := by
  constructor
  · intro h
    unfold codeCheck at h
    cases hw : decodeListL d w with
    | none =>
      first
      | (rw [hw] at h; exact absurd h (by decide))
      | (simp only [hw] at h; exact absurd h (by decide))
      | simp [hw] at h
    | some p =>
      first
      | rw [hw] at h
      | simp only [hw] at h
      have h' : p.2 = [] ∧ P p.1 ∧ encodeList e p.1 = w := of_decide_eq_true h
      exact ⟨p.1, h'.2.2.symm, h'.2.1⟩
  · rintro ⟨l, rfl, hl⟩
    have h0 : decodeListL d (encodeList e l) = some (l, []) := by
      have h1 := decodeListL_encodeList d e hd l []
      rwa [List.append_nil] at h1
    unfold codeCheck
    rw [h0]
    first
    | exact decide_eq_true ⟨rfl, hl, rfl⟩
    | simp [hl]

/-- The checker for the hub's CNF code `encodeList (encodeList encodeInt)`.
drafted by Opus, checked by Moin. -/
def cnfCheck (P : List (List ℤ) → Prop) [DecidablePred P] (w : List Bool) : Bool :=
  codeCheck (decodeListL decodeInt) (encodeList encodeInt) P w

/-- The CNF checker accepts exactly the codes of CNFs satisfying `P`.
drafted by Opus, checked by Moin. -/
theorem cnfCheck_iff (P : List (List ℤ) → Prop) [DecidablePred P] (w : List Bool) :
    cnfCheck P w = true ↔
      ∃ F : List (List ℤ), w = encodeList (encodeList encodeInt) F ∧ P F :=
  codeCheck_iff (d := decodeListL decodeInt) (e := encodeList encodeInt)
    (fun c r => decodeListL_encodeList decodeInt encodeInt decodeInt_encodeInt c r) P w

/-! ## P2: the output shape of the hub's CNF rows -/

/-- The output shape used by the hub's CNF rows: `[false, false]` on accept, `[]` on reject.
Equals the same shape over the proposition, for any decidability instance on it.
drafted by Opus, checked by Moin. -/
theorem cnfShape_eq (P : List (List ℤ) → Prop) [DecidablePred P] (w : List Bool)
    [Decidable (∃ F : List (List ℤ), w = encodeList (encodeList encodeInt) F ∧ P F)] :
    (if cnfCheck P w = true then [false, false] else [])
      = (if (∃ F : List (List ℤ), w = encodeList (encodeList encodeInt) F ∧ P F)
          then [false, false] else []) := by
  by_cases h : cnfCheck P w = true
  · rw [if_pos h, if_pos ((cnfCheck_iff P w).1 h)]
  · have h' : ¬ ∃ F : List (List ℤ), w = encodeList (encodeList encodeInt) F ∧ P F :=
      fun hx => h ((cnfCheck_iff P w).2 hx)
    rw [if_neg h, if_neg h']

/-- The same shape as functions (classical decidability on the right).
drafted by Opus, checked by Moin. -/
theorem cnfShape_funext (P : List (List ℤ) → Prop) [DecidablePred P] :
    (fun w : List Bool => if cnfCheck P w = true then [false, false] else [])
      = (fun w : List Bool =>
          @ite _ (∃ F : List (List ℤ), w = encodeList (encodeList encodeInt) F ∧ P F)
            (Classical.propDecidable _) [false, false] []) := by
  funext w
  exact @cnfShape_eq P _ w (Classical.propDecidable _)

/-- A filter whose test fails on every element is empty (own proof, no recalled name).
drafted by Opus, checked by Moin. -/
theorem filter_eq_nil_of_all_false {β : Type} (p : β → Bool) (L : List β)
    (h : ∀ a ∈ L, p a = false) : L.filter p = [] := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have ha : p a = false := h a (by simp)
    have hL : L.filter p = [] := ih (fun b hb => h b (by simp [hb]))
    first
    | simp [List.filter_cons, ha, hL]
    | simp [List.filter, ha, hL]

/-- The 15d5 count bound over all `v : ℕ` is equivalent to the bound over the absolute
values that occur in the list, which is decidable.
drafted by Opus, checked by Moin. -/
theorem occ_bound_iff (L : List ℤ) (k : ℕ) :
    (∀ v : ℕ, (L.filter (fun z => z.natAbs == v)).length ≤ k) ↔
      (∀ z ∈ L, (L.filter (fun y => y.natAbs == z.natAbs)).length ≤ k) := by
  constructor
  · intro h z _
    exact h z.natAbs
  · intro h v
    by_cases hv : ∃ z ∈ L, z.natAbs = v
    · obtain ⟨z, hz, rfl⟩ := hv
      exact h z hz
    · have h0 : L.filter (fun z => z.natAbs == v) = [] := by
        apply filter_eq_nil_of_all_false
        intro z hz
        cases hb : (z.natAbs == v) with
        | false => rfl
        | true =>
          first
          | exact absurd ⟨z, hz, beq_iff_eq.mp hb⟩ hv  -- recalled: beq_iff_eq
          | exact absurd ⟨z, hz, by simpa using hb⟩ hv
      rw [h0]
      exact Nat.zero_le k

/-- The side condition of row 15d5, in decidable form (count bound over occurring literals).
drafted by Opus, checked by Moin. -/
def cnf15d5 (F : List (List ℤ)) : Prop :=
  (∀ c ∈ F, c.length = 3 ∧ (0 : ℤ) ∉ c) ∧
    (∀ z ∈ F.flatten, (F.flatten.filter (fun y => y.natAbs == z.natAbs)).length ≤ 3)

instance cnf15d5_decidable : DecidablePred cnf15d5 := fun F => by
  unfold cnf15d5
  infer_instance

/-- `cnfCheck cnf15d5` meets row 15d5's specification clause, with the condition exactly as
the row writes it (`∀ v : ℕ`).
drafted by Opus, checked by Moin. -/
theorem cnf15d5_check_iff (w : List Bool) :
    cnfCheck cnf15d5 w = true ↔
      ∃ F : List (List ℤ), w = encodeList (encodeList encodeInt) F ∧
        (∀ c ∈ F, c.length = 3 ∧ (0 : ℤ) ∉ c) ∧
        (∀ v : ℕ, (F.flatten.filter (fun z => z.natAbs == v)).length ≤ 3) := by
  rw [cnfCheck_iff]
  unfold cnf15d5
  constructor
  · rintro ⟨F, hw, h1, h2⟩
    exact ⟨F, hw, h1, (occ_bound_iff _ 3).2 h2⟩
  · rintro ⟨F, hw, h1, h2⟩
    exact ⟨F, hw, h1, (occ_bound_iff _ 3).1 h2⟩

/-- Row 9a24's `clean`, as written (it is decidable without change).
drafted by Opus, checked by Moin. -/
def clean9a24 (F : List (List ℤ)) : Prop :=
  ∀ c ∈ F, c.length ≤ 3 ∧ (0 : ℤ) ∉ c ∧ (c.map Int.natAbs).Pairwise (fun i j => i < j)

instance clean9a24_decidable : DecidablePred clean9a24 := fun F => by
  unfold clean9a24
  infer_instance

/-! ## P3: pairs of binary strings -/

/-- A pair of binary strings, written over the alphabet `Bool ⊕ Bool`: the first string tagged
`Sum.inl`, then the second tagged `Sum.inr`. This is the `encode` of Mathlib's
`Computability.encodingProd` on two copies of `Computability.encodingList Bool`. Its length is
the sum of the two lengths. -/
def encodePair (p : List Bool × List Bool) : List (Bool ⊕ Bool) :=
  p.1.map Sum.inl ++ p.2.map Sum.inr

/-- The code of a pair is as long as both strings together.
drafted by Opus, checked by Moin. -/
theorem length_encodePair (p : List Bool × List Bool) :
    (encodePair p).length = p.1.length + p.2.length := by
  simp [encodePair]

/-- The `inl`-tagged symbols, in order. -/
def leftsOf : List (Bool ⊕ Bool) → List Bool
  | [] => []
  | Sum.inl b :: r => b :: leftsOf r
  | Sum.inr _ :: r => leftsOf r

/-- The `inr`-tagged symbols, in order. -/
def rightsOf : List (Bool ⊕ Bool) → List Bool
  | [] => []
  | Sum.inl _ :: r => rightsOf r
  | Sum.inr b :: r => b :: rightsOf r

/-- drafted by Opus, checked by Moin. -/
theorem leftsOf_append (u v : List (Bool ⊕ Bool)) :
    leftsOf (u ++ v) = leftsOf u ++ leftsOf v := by
  induction u with
  | nil => rfl
  | cons x u ih => cases x <;> simp only [List.cons_append, leftsOf, ih]

/-- drafted by Opus, checked by Moin. -/
theorem rightsOf_append (u v : List (Bool ⊕ Bool)) :
    rightsOf (u ++ v) = rightsOf u ++ rightsOf v := by
  induction u with
  | nil => rfl
  | cons x u ih => cases x <;> simp only [List.cons_append, rightsOf, ih]

/-- drafted by Opus, checked by Moin. -/
theorem leftsOf_map_inl (l : List Bool) : leftsOf (l.map Sum.inl) = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, leftsOf, ih]

/-- drafted by Opus, checked by Moin. -/
theorem leftsOf_map_inr (l : List Bool) : leftsOf (l.map Sum.inr) = [] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, leftsOf, ih]

/-- drafted by Opus, checked by Moin. -/
theorem rightsOf_map_inl (l : List Bool) : rightsOf (l.map Sum.inl) = [] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, rightsOf, ih]

/-- drafted by Opus, checked by Moin. -/
theorem rightsOf_map_inr (l : List Bool) : rightsOf (l.map Sum.inr) = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, rightsOf, ih]

/-- The first string is read back from the pair code.
drafted by Opus, checked by Moin. -/
theorem leftsOf_encodePair (p : List Bool × List Bool) : leftsOf (encodePair p) = p.1 := by
  rw [encodePair, leftsOf_append, leftsOf_map_inl, leftsOf_map_inr, List.append_nil]

/-- The second string is read back from the pair code.
drafted by Opus, checked by Moin. -/
theorem rightsOf_encodePair (p : List Bool × List Bool) : rightsOf (encodePair p) = p.2 := by
  rw [encodePair, rightsOf_append, rightsOf_map_inl, rightsOf_map_inr, List.nil_append]

/-- Different pairs have different codes.
drafted by Opus, checked by Moin. -/
theorem encodePair_injective : Function.Injective encodePair := by
  intro p q h
  have h1 : p.1 = q.1 := by rw [← leftsOf_encodePair p, ← leftsOf_encodePair q, h]
  have h2 : p.2 = q.2 := by rw [← rightsOf_encodePair p, ← rightsOf_encodePair q, h]
  first
  | exact Prod.ext h1 h2  -- recalled: Prod.ext (fst) (snd)
  | exact Prod.ext_iff.mpr ⟨h1, h2⟩  -- recalled: Prod.ext_iff
  | (obtain ⟨a, b⟩ := p
     obtain ⟨c, d⟩ := q
     simp only at h1 h2
     rw [h1, h2])

/-- Two pairs have the same code exactly when they are equal.
drafted by Opus, checked by Moin. -/
theorem encodePair_eq_iff (p q : List Bool × List Bool) :
    encodePair p = encodePair q ↔ p = q :=
  ⟨fun h => encodePair_injective h, fun h => congrArg encodePair h⟩

#print axioms bits_zero'
#print axioms bits_rec
#print axioms halving_induction
#print axioms encodeList_nil
#print axioms encodeList_cons
#print axioms decodeBits_flatMap
#print axioms ofBits_cons
#print axioms ofBits_bits
#print axioms decodeNat_encodeNat
#print axioms cond_sign_natAbs
#print axioms decodeInt_encodeInt
#print axioms decodeList_encodeList
#print axioms length_lt_encodeList
#print axioms decodeListL_encodeList
#print axioms decodeCNF_encodeCNF
#print axioms decodeCNF_encodeCNF_nil
#print axioms injective_of_decode
#print axioms encodeNat_injective
#print axioms encodeInt_injective
#print axioms encodeList_injective
#print axioms encodeCNF_injective
#print axioms length_flatMap_pairs
#print axioms length_encodeNat
#print axioms length_encodeList
#print axioms length_bits_le
#print axioms two_pow_length_bits_le
#print axioms codeCheck_iff
#print axioms cnfCheck_iff
#print axioms cnfShape_eq
#print axioms cnfShape_funext
#print axioms filter_eq_nil_of_all_false
#print axioms occ_bound_iff
#print axioms cnf15d5_check_iff
#print axioms length_encodePair
#print axioms leftsOf_append
#print axioms rightsOf_append
#print axioms leftsOf_map_inl
#print axioms leftsOf_map_inr
#print axioms rightsOf_map_inl
#print axioms rightsOf_map_inr
#print axioms leftsOf_encodePair
#print axioms rightsOf_encodePair
#print axioms encodePair_injective
#print axioms encodePair_eq_iff

end VETM.Codes
