import OMAStatements.S_oeis_a289077

/-!
# Proof of binary replacement lengths in A289077

Starting from `word 6`, every iterate `word (n + 6)` decomposes into a fixed
13-block morphism under `rewrite`: a prefix block `P`, eight interior blocks
`ONE, B1, ..., B7` (each starting with `true` and preserving clean rewrite
boundaries whenever followed by `true`), and a 4-cycle of tail blocks
`T0 -> T1 -> T2 -> T3 -> B6 T0` (each starting with `true`).

The length contribution `blkLen n b` of every block `b` satisfies the exact
7th-order linear recurrence of `reference` for all `n : ℕ`, proved by induction
on `n` directly from the morphism rules. Combining this with direct checks for
`n ≤ 12` yields `((word n).length : ℤ) = reference n` for all `n`.
-/

namespace OMA.A289077Proof

open OMA.S_oeis_a289077

inductive Block where
  | P | ONE | B1 | B2 | B3 | B4 | B5 | B6 | B7 | T0 | T1 | T2 | T3
  deriving DecidableEq

def decodeBlock : Block → List Bool
  | .P   => [false, false, true, false, true, false, false, true, false, false, false, true]
  | .ONE => [true]
  | .B1  => [true, false, false, true, false, false, true]
  | .B2  => [true, false, false, false, true]
  | .B3  => [true, false, false, true, false, true]
  | .B4  => [true, false, false, false, false, true, false, true]
  | .B5  => [true, false, true]
  | .B6  => [true, false, false, false, false, true, false, false, true]
  | .B7  => [true, false, false, true]
  | .T0  => [true, false]
  | .T1  => [true, false, false]
  | .T2  => [true, false, false, false]
  | .T3  => [true, false, false, false, false, true, false]

def stepBlock : Block → List Block
  | .P   => [.P, .B1, .ONE]
  | .ONE => [.ONE]
  | .B1  => [.B2, .B3]
  | .B2  => [.B4]
  | .B3  => [.B2, .B5, .ONE]
  | .B4  => [.B6, .B5, .ONE]
  | .B5  => [.B7]
  | .B6  => [.B6, .B3]
  | .B7  => [.B2, .ONE]
  | .T0  => [.T1]
  | .T1  => [.T2]
  | .T2  => [.T3]
  | .T3  => [.B6, .T0]

def decode (L : List Block) : List Bool :=
  L.flatMap decodeBlock

def step (L : List Block) : List Block :=
  L.flatMap stepBlock

def stepN : ℕ → List Block → List Block
  | 0, L => L
  | n + 1, L => step (stepN n L)

def IsInterior : Block → Prop
  | .ONE | .B1 | .B2 | .B3 | .B4 | .B5 | .B6 | .B7 => True
  | _ => False

def IsTail : Block → Prop
  | .T0 | .T1 | .T2 | .T3 => True
  | _ => False

def tailEmit : Block → List Block
  | .T3 => [.B6]
  | _ => []

def tailNext : Block → Block
  | .T0 => .T1
  | .T1 => .T2
  | .T2 => .T3
  | _ => .T0

lemma decodeBlock_starts_true {b : Block} (hb : IsInterior b ∨ IsTail b) :
    ∃ w, decodeBlock b = true :: w := by
  cases b <;> simp [IsInterior, IsTail] at hb <;> exact ⟨_, rfl⟩

lemma rewrite_decodeBlock_P (w : List Bool) :
    rewrite (decodeBlock .P ++ w) = decode (stepBlock .P) ++ rewrite w := by
  rfl

lemma rewrite_decodeBlock_interior {b : Block} (hb : IsInterior b) (w : List Bool) :
    rewrite (decodeBlock b ++ true :: w) = decode (stepBlock b) ++ rewrite (true :: w) := by
  cases b <;> simp [IsInterior] at hb <;> rfl

lemma rewrite_decodeBlock_tail {t : Block} (ht : IsTail t) :
    rewrite (decodeBlock t) = decode (stepBlock t) := by
  cases t <;> simp [IsTail] at ht <;> rfl

lemma rewrite_decode_interior {L : List Block} {tail : List Bool}
    (hL : ∀ b ∈ L, IsInterior b) (htail : ∃ w, tail = true :: w) :
    rewrite (decode L ++ tail) = decode (step L) ++ rewrite tail := by
  induction L with
  | nil => simp [decode, step]
  | cons b bs ih =>
    have hb : IsInterior b := hL b (by simp)
    have hbs : ∀ x ∈ bs, IsInterior x := fun x hx => hL x (by simp [hx])
    have hnext : ∃ w, decode bs ++ tail = true :: w := by
      cases bs with
      | nil => simpa [decode] using htail
      | cons c cs =>
        obtain ⟨w, hw⟩ := decodeBlock_starts_true (Or.inl (hbs c (by simp)))
        exact ⟨w ++ decode cs ++ tail, by simp [decode, hw, List.append_assoc]⟩
    obtain ⟨w, hw⟩ := hnext
    calc
      rewrite (decode (b :: bs) ++ tail)
          = rewrite (decodeBlock b ++ (decode bs ++ tail)) := by
            simp [decode, List.append_assoc]
      _ = rewrite (decodeBlock b ++ true :: w) := by rw [hw]
      _ = decode (stepBlock b) ++ rewrite (true :: w) :=
            rewrite_decodeBlock_interior hb w
      _ = decode (stepBlock b) ++ rewrite (decode bs ++ tail) := by rw [← hw]
      _ = decode (stepBlock b) ++ (decode (step bs) ++ rewrite tail) := by rw [ih hbs]
      _ = decode (step (b :: bs)) ++ rewrite tail := by
            simp [decode, step, List.flatMap_append, List.append_assoc]

lemma rewrite_decode_valid {L : List Block} {t : Block}
    (hL : ∀ b ∈ L, IsInterior b) (ht : IsTail t) :
    rewrite (decode (.P :: L ++ [t])) = decode (step (.P :: L ++ [t])) := by
  have hstart : ∃ w, decodeBlock t = true :: w := decodeBlock_starts_true (Or.inr ht)
  have h1 : decode (.P :: L ++ [t]) = decodeBlock .P ++ (decode L ++ decodeBlock t) := by
    simp [decode, List.flatMap_append]
  rw [h1, rewrite_decodeBlock_P, rewrite_decode_interior hL hstart, rewrite_decodeBlock_tail ht]
  simp [decode, step, List.flatMap_append]

lemma stepBlock_interior {b : Block} (hb : IsInterior b) :
    ∀ c ∈ stepBlock b, IsInterior c := by
  cases b <;> simp [IsInterior] at hb <;> simp [stepBlock, IsInterior]

lemma stepBlock_tail {t : Block} (ht : IsTail t) :
    stepBlock t = tailEmit t ++ [tailNext t] ∧
      (∀ c ∈ tailEmit t, IsInterior c) ∧ IsTail (tailNext t) := by
  cases t <;> simp [IsTail] at ht <;> simp [stepBlock, tailEmit, tailNext, IsInterior, IsTail]

lemma step_preserves_valid {L : List Block} {t : Block}
    (hL : ∀ b ∈ L, IsInterior b) (ht : IsTail t) :
    ∃ L' t', step (.P :: L ++ [t]) = .P :: L' ++ [t'] ∧
      (∀ b ∈ L', IsInterior b) ∧ IsTail t' := by
  obtain ⟨hteq, hemit, hnext⟩ := stepBlock_tail ht
  refine ⟨.B1 :: .ONE :: step L ++ tailEmit t, tailNext t, ?_, ?_, hnext⟩
  · simp only [step, List.cons_append, List.flatMap_cons, List.flatMap_append,
      List.flatMap_nil, List.append_nil]
    rw [hteq]
    simp [stepBlock, List.append_assoc]
  · intro c hc
    simp only [List.cons_append, List.mem_cons, List.mem_append, step, List.mem_flatMap] at hc
    rcases hc with rfl | rfl | ⟨b, hb, hcb⟩ | hc
    · trivial
    · trivial
    · exact stepBlock_interior (hL b hb) c hcb
    · exact hemit c hc

def initBody : List Block := [.B1, .ONE, .B2, .B3, .ONE, .B4, .B2]

def init6 : List Block := .P :: initBody ++ [.T0]

lemma word_six_eq : word 6 = decode init6 := by
  decide

lemma word_add_six_aux (n : ℕ) :
    ∃ L t, stepN n init6 = .P :: L ++ [t] ∧
      (∀ b ∈ L, IsInterior b) ∧ IsTail t ∧
      word (n + 6) = decode (stepN n init6) := by
  induction n with
  | zero =>
    refine ⟨initBody, .T0, rfl, ?_, trivial, word_six_eq⟩
    intro b hb
    simp only [initBody, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  | succ n ih =>
    obtain ⟨L, t, hform, hL, ht, hword⟩ := ih
    obtain ⟨L', t', hstep, hL', ht'⟩ := step_preserves_valid hL ht
    refine ⟨L', t', ?_, hL', ht', ?_⟩
    · simp only [stepN, hform, hstep]
    · show rewrite (word (n + 6)) = decode (step (stepN n init6))
      rw [hword, hform, rewrite_decode_valid hL ht]

lemma word_add_six (n : ℕ) : word (n + 6) = decode (stepN n init6) :=
  (word_add_six_aux n).choose_spec.choose_spec.2.2.2

def blkLen : ℕ → Block → ℤ
  | 0, b => ((decodeBlock b).length : ℤ)
  | n + 1, b => ((stepBlock b).map (blkLen n)).sum

lemma stepN_succ_right (n : ℕ) (L : List Block) :
    stepN (n + 1) L = stepN n (step L) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg step ih

lemma decode_length_eq (n : ℕ) (L : List Block) :
    ((decode (stepN n L)).length : ℤ) = (L.map (blkLen n)).sum := by
  induction n generalizing L with
  | zero =>
    induction L with
    | nil => simp [decode, stepN]
    | cons b bs ih =>
      simp only [stepN, decode, List.flatMap_cons, List.length_append,
        Int.natCast_add, List.map_cons, List.sum_cons]
      rw [← ih]
      rfl
  | succ n ih =>
    rw [stepN_succ_right, ih (step L)]
    induction L with
    | nil => simp [step]
    | cons b bs ihL =>
      simp only [step, List.flatMap_cons, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons]
      rw [← ihL]
      rfl

lemma blkLen_rec (n : ℕ) (b : Block) :
    blkLen (n + 7) b =
      2 * blkLen (n + 6) b + blkLen (n + 5) b - 4 * blkLen (n + 4) b +
      2 * blkLen (n + 3) b + blkLen (n + 2) b - 2 * blkLen (n + 1) b + blkLen n b := by
  induction n generalizing b with
  | zero =>
    cases b <;> decide
  | succ n ih =>
    have h1 : blkLen ((n + 1) + 7) b = ((stepBlock b).map (blkLen (n + 7))).sum := rfl
    have h2 : blkLen ((n + 1) + 6) b = ((stepBlock b).map (blkLen (n + 6))).sum := rfl
    have h3 : blkLen ((n + 1) + 5) b = ((stepBlock b).map (blkLen (n + 5))).sum := rfl
    have h4 : blkLen ((n + 1) + 4) b = ((stepBlock b).map (blkLen (n + 4))).sum := rfl
    have h5 : blkLen ((n + 1) + 3) b = ((stepBlock b).map (blkLen (n + 3))).sum := rfl
    have h6 : blkLen ((n + 1) + 2) b = ((stepBlock b).map (blkLen (n + 2))).sum := rfl
    have h7 : blkLen ((n + 1) + 1) b = ((stepBlock b).map (blkLen (n + 1))).sum := rfl
    have h8 : blkLen (n + 1) b = ((stepBlock b).map (blkLen n)).sum := rfl
    rw [h1, h2, h3, h4, h5, h6, h7, h8]
    cases b <;>
      simp only [stepBlock, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Int.add_zero, ih] <;>
      omega

lemma seqLen_rec (n : ℕ) (L : List Block) :
    (L.map (blkLen (n + 7))).sum =
      2 * (L.map (blkLen (n + 6))).sum + (L.map (blkLen (n + 5))).sum -
      4 * (L.map (blkLen (n + 4))).sum + 2 * (L.map (blkLen (n + 3))).sum +
      (L.map (blkLen (n + 2))).sum - 2 * (L.map (blkLen (n + 1))).sum +
      (L.map (blkLen n)).sum := by
  induction L with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hb := blkLen_rec n b
    omega

lemma seqLen_eq_reference (m : ℕ) :
    (init6.map (blkLen m)).sum = reference (m + 6) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | 5 => decide
    | 6 => decide
    | k + 7 =>
      rw [seqLen_rec k init6]
      have h0 := ih k (by omega)
      have h1 := ih (k + 1) (by omega)
      have h2 := ih (k + 2) (by omega)
      have h3 := ih (k + 3) (by omega)
      have h4 := ih (k + 4) (by omega)
      have h5 := ih (k + 5) (by omega)
      have h6 := ih (k + 6) (by omega)
      rw [h0, h1, h2, h3, h4, h5, h6]
      show 2 * reference (k + 12) + reference (k + 11) - 4 * reference (k + 10) +
        2 * reference (k + 9) + reference (k + 8) - 2 * reference (k + 7) +
        reference (k + 6) = reference ((k + 3) + 10)
      simp only [reference]

theorem main_proof : ∀ n : ℕ, ((word n).length : ℤ) = reference n
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | 4 => by decide
  | 5 => by decide
  | m + 6 => by
    rw [word_add_six m, decode_length_eq m init6, seqLen_eq_reference m]

end OMA.A289077Proof

open OMA.A289077Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a289077.main :=
  main_proof
