import Mathlib

/-!
# VETM.Codes: the pure decoder layer for the hub's self-delimiting codes

Decoders for `encodeNat`, `encodeInt`, `encodeList` with encode-then-decode round trips,
injectivity, the CNF instance, and code lengths. No Turing machines.
Drafted by Opus (council meta session 2026-12-10-2232, ask 1), checked by Moin: compiled with
leancheck on the judge image (Lean 4.36.0, pinned Mathlib), standard axioms only.
Never-smelly section and the f6a0939b4171 decoder spec: adapted by Moin, frame from D5 II.2.8,
IM Arsenal/Decode.lean (Steven Hrovat). Need: row f6a0939b4171 asks for a decoder `p` with
`p w = some r ↔ valid w r`; its prior dead end reads "The linked results do not give the typed TM2
decoder ... The existing parsing primitives are not an end-to-end certified machine."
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


/-! ## Never-smelly decoders (frame: D5 II.2.8, IM Arsenal/Decode.lean)

English first: a decoder for a hub code is right exactly when it is never smelly, i.e. a left
inverse of the encoding (`never_smelly_iff`, D5 II.2.8, IM `Arsenal/Decode.lean`, Steven Hrovat).
Here the decoders above are packaged that way for whole codes, for products, for the
`Option`-tagged codes the hub's decoder rows use, and with a re-encode check so that a decoder
returns `some r` exactly on the canonical code of `r`. Adapted by Moin. -/

/-- A state is smelly when decoding its encoding does not return it. From D5 II.2.8,
IM Arsenal/Decode.lean (`Arsenal.Decode.Smelly`, body copied unchanged). -/
def Smelly {α β : Type*} (enc : α → β) (dec : β → α) (x : α) : Prop := dec (enc x) ≠ x

/-- A decoder is never smelly exactly when it is a left inverse of the encoding. From D5 II.2.8,
IM Arsenal/Decode.lean (`never_smelly_iff`, statement and proof copied). -/
theorem never_smelly_iff {α β : Type*} (enc : α → β) (dec : β → α) :
    (∀ x, ¬ Smelly enc dec x) ↔ Function.LeftInverse dec enc := by
  simp [Smelly, Function.LeftInverse]

/-- Two prefix decoders in a row decode the concatenated code of a pair. Adapted by Moin. -/
def decodeProd {α β : Type} (d₁ : List Bool → Option (α × List Bool))
    (d₂ : List Bool → Option (β × List Bool)) (w : List Bool) : Option ((α × β) × List Bool) :=
  (d₁ w).bind fun p => (d₂ p.2).map fun q => ((p.1, q.1), q.2)

/-- The pair decoder reads back the pair's code and returns the rest. Adapted by Moin. -/
theorem decodeProd_round {α β : Type} {d₁ : List Bool → Option (α × List Bool)}
    {d₂ : List Bool → Option (β × List Bool)} {e₁ : α → List Bool} {e₂ : β → List Bool}
    (h₁ : ∀ a r, d₁ (e₁ a ++ r) = some (a, r)) (h₂ : ∀ b r, d₂ (e₂ b ++ r) = some (b, r))
    (x : α × β) (r : List Bool) : decodeProd d₁ d₂ (e₁ x.1 ++ e₂ x.2 ++ r) = some (x, r) := by
  simp [decodeProd, List.append_assoc, h₁, h₂]

/-- The whole-code decoder: accept only when nothing is left over. Adapted by Moin. -/
def closeDec {α : Type} (d : List Bool → Option (α × List Bool)) (w : List Bool) : Option α :=
  match d w with
  | some (a, []) => some a
  | _ => none

/-- The whole-code decoder returns `a` on the code of `a` (the never-smelly property with the
`Option` wrapper). Frame: D5 II.2.8, IM Arsenal/Decode.lean. Adapted by Moin. -/
theorem closeDec_enc {α : Type} {d : List Bool → Option (α × List Bool)}
    {e : α → List Bool} (hd : ∀ a r, d (e a ++ r) = some (a, r)) (a : α) :
    closeDec d (e a) = some a := by
  have h := hd a []
  rw [List.append_nil] at h
  simp [closeDec, h]

/-- The hub's `Option`-tagged code: `none` is the empty string, `some r` is `true` then the code
of `r` (the `code` of row f6a0939b4171). -/
def optCode {α : Type} (e : α → List Bool) (t : Option α) : List Bool :=
  t.elim ([] : List Bool) (fun r => true :: e r)

/-- Decoder for the `Option`-tagged code. Adapted by Moin. -/
def optDec {α : Type} (d : List Bool → Option (α × List Bool)) : List Bool → Option α
  | true :: w => closeDec d w
  | _ => none

/-- The `Option`-tagged decoder is never smelly: it is a left inverse of `optCode e`.
From D5 II.2.8, IM Arsenal/Decode.lean (`never_smelly_iff`). Adapted by Moin. -/
theorem optDec_leftInverse {α : Type} {d : List Bool → Option (α × List Bool)}
    {e : α → List Bool} (hd : ∀ a r, d (e a ++ r) = some (a, r)) :
    Function.LeftInverse (optDec d) (optCode e) := by
  intro t
  cases t with
  | none => rfl
  | some a =>
    have h := hd a []
    rw [List.append_nil] at h
    simp [optCode, optDec, closeDec, h]

/-- So the `Option`-tagged decoder is never smelly anywhere. Adapted by Moin. -/
theorem optDec_never_smelly {α : Type} {d : List Bool → Option (α × List Bool)}
    {e : α → List Bool} (hd : ∀ a r, d (e a ++ r) = some (a, r)) :
    ∀ t, ¬ Smelly (optCode e) (optDec d) t :=
  (never_smelly_iff _ _).2 (optDec_leftInverse hd)

/-- The checked decoder: decode, re-encode, compare, then test `P`. Adapted by Moin. -/
def checkedDec {α : Type} (d : List Bool → Option (α × List Bool)) (e : α → List Bool)
    (P : α → Prop) [DecidablePred P] (w : List Bool) : Option α :=
  match d w with
  | some (a, []) => if e a = w ∧ P a then some a else none
  | _ => none

/-- The checked decoder returns `some a` exactly on the canonical code of an `a` with `P a`;
non-canonical codes are refused, so the re-encode check removes the decoders' only smell.
Frame: D5 II.2.8, IM Arsenal/Decode.lean. Adapted by Moin. -/
theorem checkedDec_iff {α : Type} {d : List Bool → Option (α × List Bool)} {e : α → List Bool}
    (hd : ∀ a r, d (e a ++ r) = some (a, r)) (P : α → Prop) [DecidablePred P]
    (w : List Bool) (a : α) : checkedDec d e P w = some a ↔ w = e a ∧ P a := by
  constructor
  · intro h
    unfold checkedDec at h
    split at h
    · rename_i b hb
      split_ifs at h with hc
      cases h
      exact ⟨hc.1.symm, hc.2⟩
    · cases h
  · rintro ⟨rfl, hP⟩
    have h := hd a []
    rw [List.append_nil] at h
    simp [checkedDec, h, hP]


/-! ## Row f6a0939b4171 (B2-129 piece 1/2): the decoder half, pure

The row asks for `p : List Bool → Option R` with `ComputableInPolyTime (fun x => x) code p` and
`∀ w r, p w = some r ↔ valid w r`. The theorem below proves the second conjunct for an explicit
`p` (a checked, never-smelly decoder); the poly-time machine for `p` is the open step.
The statement is the row's, with the `ComputableInPolyTime` conjunct removed, over the local
byte-for-byte copies of `encodeNat` / `encodeInt` / `encodeList`. Adapted by Moin. -/

open Classical in
/-- An explicit decoder meets the row's validity spec: it returns `some r` exactly when `w` is
the canonical raw code of `r` and `r` passes the row's checks. Frame: D5 II.2.8, IM
Arsenal/Decode.lean (never smelly = left inverse). Adapted by Moin. -/
theorem f6a0_decoder_spec :
    let P := ℤ × ℤ; let R := List P × List (P × P × List P) × ℕ;
    let c := fun p : P => encodeInt p.1 ++ encodeInt p.2;
    let raw := fun r : R => encodeList c r.1 ++ encodeList (fun e : P × P × List P => c e.1 ++ c e.2.1 ++ encodeList c e.2.2) r.2.1 ++ encodeNat r.2.2;
    let valid := fun (w : List Bool) (r : R) => let V := r.1; let E := r.2.1; let I := E.flatMap (fun e => e.2.2); w = raw r ∧ V.Nodup ∧ I.Nodup ∧ (∀ z ∈ I, z ∉ V) ∧ (∀ e ∈ E, e.1 ∈ V ∧ e.2.1 ∈ V ∧ e.1 ≠ e.2.1 ∧ 3 ∣ e.2.2.length ∧ let path := e.1 :: (e.2.2 ++ [e.2.1]); ∀ j : ℕ, j+1 < path.length → let a := path.getD j (0,0); let b := path.getD (j+1) (0,0); (a.1-b.1).natAbs + (a.2-b.2).natAbs = 1);
    ∃ p : List Bool → Option R, ∀ (w : List Bool) (r : R), p w = some r ↔ valid w r := by
  intro P R c raw valid
  -- prefix decoders, each with its round trip
  let dP : List Bool → Option (P × List Bool) := decodeProd decodeInt decodeInt
  have hP : ∀ a r, dP (c a ++ r) = some (a, r) := fun a r =>
    decodeProd_round decodeInt_encodeInt decodeInt_encodeInt a r
  let eE := fun e : P × P × List P => c e.1 ++ c e.2.1 ++ encodeList c e.2.2
  let dE : List Bool → Option ((P × P × List P) × List Bool) :=
    decodeProd dP (decodeProd dP (decodeListL dP))
  have hE : ∀ a r, dE (eE a ++ r) = some (a, r) := by
    intro a r
    have h := decodeProd_round (d₁ := dP) (e₁ := c)
      (e₂ := fun q : P × List P => c q.1 ++ encodeList c q.2) hP
      (fun q r' => decodeProd_round hP (decodeListL_encodeList dP c hP) q r') a r
    simpa [eE, List.append_assoc] using h
  let dR : List Bool → Option (R × List Bool) :=
    decodeProd (decodeListL dP) (decodeProd (decodeListL dE) decodeNat)
  have hR : ∀ a r, dR (raw a ++ r) = some (a, r) := by
    intro a r
    have h := decodeProd_round (d₁ := decodeListL dP) (e₁ := encodeList c)
      (e₂ := fun q : List (P × P × List P) × ℕ => encodeList eE q.1 ++ encodeNat q.2)
      (decodeListL_encodeList dP c hP)
      (fun q r' => decodeProd_round (decodeListL_encodeList dE eE hE) decodeNat_encodeNat q r') a r
    simpa [raw, eE, List.append_assoc] using h
  let Q : R → Prop := fun r => valid (raw r) r
  refine ⟨checkedDec dR raw Q, fun w r => ?_⟩
  rw [checkedDec_iff hR Q w r]
  constructor
  · rintro ⟨rfl, hq⟩; exact hq
  · intro hv
    have hw : w = raw r := hv.1
    subst hw
    exact ⟨rfl, hv⟩


end VETM.Codes

#print axioms VETM.Codes.never_smelly_iff
#print axioms VETM.Codes.decodeProd_round
#print axioms VETM.Codes.closeDec_enc
#print axioms VETM.Codes.optDec_leftInverse
#print axioms VETM.Codes.optDec_never_smelly
#print axioms VETM.Codes.checkedDec_iff


#print axioms VETM.Codes.f6a0_decoder_spec
