import OMAStatements.S_oeis_a179776

-- Problem: A179776: Quadrisection of the fourth central column of triangle A122245, a(n) = A179775((4*n)-2).
-- Upstream: formal-conjectures statements/oeis-a179776.lean:0 (declaration OMA.S_oeis_a179776.main)
-- Credit: @nijv (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA_A179776_Proof

open OMA.S_oeis_a179776

/-! ## Section 1: Binary trees, bits, and Word correspondence -/

inductive BTree
  | leaf
  | fork (l r : BTree)
  deriving DecidableEq

namespace BTree

def size : BTree → ℕ
  | leaf => 0
  | fork l r => 1 + l.size + r.size

def toWord : BTree → Word
  | leaf => OMA.S_oeis_a179776.leaf
  | fork l r => OMA.S_oeis_a179776.fork l.toWord r.toWord

def reflect : BTree → BTree
  | leaf => leaf
  | fork l r => fork r.reflect l.reflect

def bits : BTree → List Bool
  | leaf => [false]
  | fork l r => true :: (l.bits ++ r.bits)

def bitsInit : BTree → List Bool
  | leaf => []
  | fork l r => true :: (l.bits ++ r.bitsInit)

def bitsRevAcc : BTree → List Bool → List Bool
  | leaf, acc => false :: acc
  | fork l r, acc => bitsRevAcc r (bitsRevAcc l (true :: acc))

@[simp] theorem reflect_involutive (t : BTree) : t.reflect.reflect = t := by
  induction t with
  | leaf => rfl
  | fork l r ihl ihr => simp [reflect, ihl, ihr]

@[simp] theorem bits_length (t : BTree) : t.bits.length = 2 * t.size + 1 := by
  induction t with
  | leaf => rfl
  | fork l r ihl ihr => simp [bits, size, ihl, ihr]; omega

@[simp] theorem bitsInit_length (t : BTree) : t.bitsInit.length = 2 * t.size := by
  induction t with
  | leaf => rfl
  | fork l r ihl ihr => simp [bitsInit, size, bits_length, ihr]; omega

@[simp] theorem toWord_width (t : BTree) : t.toWord.width = 2 * t.size + 1 := by
  induction t with
  | leaf => rfl
  | fork l r ihl ihr => simp [toWord, OMA.S_oeis_a179776.fork, size, ihl, ihr]; omega

theorem bits_eq_bitsInit_append_false (t : BTree) : t.bits = t.bitsInit ++ [false] := by
  induction t with
  | leaf => rfl
  | fork l r _ ihr =>
    simp only [bits, bitsInit, List.cons_append, List.append_assoc]
    rw [← ihr]

theorem bitsRevAcc_eq (t : BTree) (acc : List Bool) :
    t.bitsRevAcc acc = t.bits.reverse ++ acc := by
  induction t generalizing acc with
  | leaf => rfl
  | fork l r ihl ihr =>
    simp [bitsRevAcc, bits, ihl, ihr, List.append_assoc]

theorem bitsRevAcc_nil (t : BTree) : t.bitsRevAcc [] = t.bits.reverse := by
  simp [bitsRevAcc_eq]

theorem bitsInit_reverse_eq_tail (t : BTree) :
    t.bitsInit.reverse = (t.bitsRevAcc []).tail := by
  rw [bitsRevAcc_nil, bits_eq_bitsInit_append_false]
  simp

theorem bits_tail_reverse_fork (l r : BTree) :
    (fork l r).bits.tail.reverse = bitsRevAcc r (bitsRevAcc l []) := by
  simp [bits, bitsRevAcc_eq]

end BTree

/-! ## Section 2: `bitsToNat`, `Nat.digits`, `testBit`, and `encodePair` -/

def bitsToNatStep (acc : ℕ) (b : Bool) : ℕ :=
  2 * acc + if b then 1 else 0

def bitsToNat (bs : List Bool) : ℕ :=
  bs.foldl bitsToNatStep 0

theorem foldl_bitsToNatStep (acc : ℕ) (bs : List Bool) :
    bs.foldl bitsToNatStep acc = acc * 2 ^ bs.length + bitsToNat bs := by
  induction bs generalizing acc with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
    simp only [bitsToNat, List.foldl_cons, List.length_cons, pow_succ]
    rw [ih (bitsToNatStep acc b), ih (bitsToNatStep 0 b)]
    simp only [bitsToNatStep]
    ring

theorem bitsToNat_append (a b : List Bool) :
    bitsToNat (a ++ b) = bitsToNat a * 2 ^ b.length + bitsToNat b := by
  simp only [bitsToNat, List.foldl_append]
  exact foldl_bitsToNatStep (bitsToNat a) b

@[simp] theorem bitsToNat_nil : bitsToNat [] = 0 := rfl
@[simp] theorem bitsToNat_singleton_false : bitsToNat [false] = 0 := rfl
@[simp] theorem bitsToNat_singleton_true : bitsToNat [true] = 1 := rfl

theorem bitsToNat_cons_true (bs : List Bool) :
    bitsToNat (true :: bs) = 2 ^ bs.length + bitsToNat bs := by
  have h := bitsToNat_append [true] bs
  simpa using h

theorem bitsToNat_append_false (bs : List Bool) :
    bitsToNat (bs ++ [false]) = 2 * bitsToNat bs := by
  rw [bitsToNat_append]
  simp [Nat.mul_comm]

theorem bitsToNat_append_pair (bs : List Bool) (b1 b0 : Bool) :
    bitsToNat (bs ++ [b1, b0]) =
      4 * bitsToNat bs + ((if b1 then 2 else 0) + (if b0 then 1 else 0)) := by
  rw [bitsToNat_append]
  cases b1 <;> cases b0 <;> simp [bitsToNat, bitsToNatStep] <;> ring

theorem toWord_bits_eq (t : BTree) : t.toWord.bits = bitsToNat t.bits := by
  induction t with
  | leaf => rfl
  | fork l r ihl ihr =>
    simp only [BTree.toWord, OMA.S_oeis_a179776.fork, BTree.bits]
    rw [bitsToNat_cons_true, bitsToNat_append, List.length_append,
        BTree.bits_length, BTree.bits_length, BTree.toWord_width, BTree.toWord_width, ihl, ihr]
    ring

theorem toWord_bits_div_two (t : BTree) :
    t.toWord.bits / 2 = bitsToNat t.bitsInit := by
  rw [toWord_bits_eq, BTree.bits_eq_bitsInit_append_false, bitsToNat_append_false]
  omega

theorem ofDigits_bits_reverse (bs : List Bool) :
    Nat.ofDigits 2 (bs.reverse.map (fun b => if b then 1 else 0)) = bitsToNat bs := by
  induction bs using List.reverseRecOn with
  | nil => simp
  | append_singleton a b ih =>
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
               List.map_cons, Nat.ofDigits_cons, ih]
    rw [bitsToNat_append]
    cases b <;> simp [bitsToNat, bitsToNatStep] <;> ring

theorem digits_bitsToNat_cons_true (bs : List Bool) :
    Nat.digits 2 (bitsToNat (true :: bs)) =
      (true :: bs).reverse.map (fun b => if b then 1 else 0) := by
  rw [← ofDigits_bits_reverse]
  apply Nat.digits_ofDigits 2 (by omega)
  · intro l hl
    rcases List.mem_map.mp hl with ⟨b, _, rfl⟩
    cases b <;> decide
  · intro hne
    simp only [List.reverse_cons, List.map_append, List.map_singleton, List.getLast_append_singleton]
    decide

theorem testBit_bitsToNat (bs : List Bool) (k : ℕ) :
    (bitsToNat bs).testBit k = bs.reverse.getD k false := by
  induction bs using List.reverseRecOn generalizing k with
  | nil => simp
  | append_singleton a b ih =>
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
    rw [bitsToNat_append]
    have h1 : bitsToNat a * 2 ^ [b].length + bitsToNat [b] =
        2 * bitsToNat a + if b then 1 else 0 := by
      cases b <;> simp [bitsToNat, bitsToNatStep] <;> ring
    rw [h1]
    cases k with
    | zero =>
      cases b <;> simp [Nat.testBit_zero]
    | succ k' =>
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero, List.getD_cons_succ]
        rw [Nat.testBit_succ, Nat.mul_div_right _ (by omega), ih]
      | true =>
        simp only [↓reduceIte, List.getD_cons_succ]
        rw [Nat.testBit_succ]
        have hdiv : (2 * bitsToNat a + 1) / 2 = bitsToNat a := by omega
        rw [hdiv, ih]

def encodePair (A B : BTree) : ℕ :=
  2 * (2 ^ (2 * (A.size + B.size) + 2) + (BTree.fork A B).toWord.bits / 2)

theorem encodePair_eq_bitsToNat (A B : BTree) :
    encodePair A B = bitsToNat (true :: true :: (A.bits ++ B.bits)) := by
  unfold encodePair
  rw [toWord_bits_div_two]
  simp only [BTree.bitsInit]
  have hlen : (true :: (A.bits ++ B.bitsInit)).length = 2 * (A.size + B.size) + 2 := by
    simp [BTree.bits_length, BTree.bitsInit_length]; omega
  rw [← hlen, ← bitsToNat_cons_true, ← bitsToNat_append_false]
  congr 1
  simp only [List.cons_append, List.append_assoc]
  rw [← BTree.bits_eq_bitsInit_append_false]

/-! ## Section 3: Bridge `baseFourScan` and `reflectionStep` to `BTree` -/

def c0 : BTree := .fork .leaf .leaf

def b4StepTree (d : ℕ) (st : List BTree) : List BTree :=
  match d, st with
  | 0, rest => .fork .leaf .leaf :: rest
  | 1, right :: rest => .fork .leaf right :: rest
  | 2, left :: rest => .fork left .leaf :: rest
  | 3, left :: right :: rest => .fork left right :: rest
  | _, rest => rest

def b4StepRefl (d : ℕ) (st : List BTree) : List BTree :=
  match d, st with
  | 0, rest => .fork .leaf .leaf :: rest
  | 1, right :: rest => .fork right .leaf :: rest
  | 2, left :: rest => .fork .leaf left :: rest
  | 3, left :: right :: rest => .fork right left :: rest
  | _, rest => rest

def b4ScanRev : List Bool → List BTree → List BTree
  | b0 :: b1 :: rest, st =>
      b4ScanRev rest (b4StepTree ((if b1 then 2 else 0) + (if b0 then 1 else 0)) st)
  | _, st => st

def b4ScanStep (b0 b1 : Bool) (st : List BTree) : List BTree :=
  match b0, b1, st with
  | false, false, rest => .fork .leaf .leaf :: rest
  | true, false, right :: rest => .fork right .leaf :: rest
  | false, true, left :: rest => .fork .leaf left :: rest
  | true, true, left :: right :: rest => .fork right left :: rest
  | _, _, rest => rest

def b4ScanLoop : List Bool → Option Bool → List BTree → List BTree
  | [], _, st => st
  | b :: rest, none, st => b4ScanLoop rest (some b) st
  | b1 :: rest, some b0, st => b4ScanLoop rest none (b4ScanStep b0 b1 st)

def b4ScanRevRefl (rev : List Bool) (st : List BTree) : List BTree :=
  b4ScanLoop rev none st

theorem b4ScanRevRefl_cons_cons (b0 b1 : Bool) (rest : List Bool) (st : List BTree) :
    b4ScanRevRefl (b0 :: b1 :: rest) st =
      b4ScanRevRefl rest (b4StepRefl ((if b1 then 2 else 0) + (if b0 then 1 else 0)) st) := by
  cases b0 <;> cases b1
  · rfl
  · cases st <;> rfl
  · cases st <;> rfl
  · cases st with
    | nil => rfl
    | cons _ st => cases st <;> rfl

theorem b4StepTree_map_toWord (d : ℕ) (st : List BTree) :
    baseFourStep d (st.map BTree.toWord) = (b4StepTree d st).map BTree.toWord := by
  match d, st with
  | 0, rest => rfl
  | 1, [] => rfl
  | 1, _ :: _ => rfl
  | 2, [] => rfl
  | 2, _ :: _ => rfl
  | 3, [] => rfl
  | 3, [_] => rfl
  | 3, _ :: _ :: _ => rfl
  | d + 4, rest => rfl

theorem b4StepTree_map_reflect (d : ℕ) (st : List BTree) :
    (b4StepTree d st).map BTree.reflect = b4StepRefl d (st.map BTree.reflect) := by
  match d, st with
  | 0, rest => rfl
  | 1, [] => rfl
  | 1, _ :: _ => rfl
  | 2, [] => rfl
  | 2, _ :: _ => rfl
  | 3, [] => rfl
  | 3, [_] => rfl
  | 3, _ :: _ :: _ => rfl
  | d + 4, rest => rfl

theorem b4ScanRev_map_reflect (rev : List Bool) (st : List BTree) :
    (b4ScanRev rev st).map BTree.reflect = b4ScanRevRefl rev (st.map BTree.reflect) := by
  match rev with
  | [] => rfl
  | [b] => cases b <;> rfl
  | b0 :: b1 :: rest =>
    rw [b4ScanRev, b4ScanRevRefl_cons_cons, b4ScanRev_map_reflect rest, b4StepTree_map_reflect]

theorem b4ScanRevRefl_append (r1 r2 : List Bool) (h : Even r1.length) (st : List BTree) :
    b4ScanRevRefl (r1 ++ r2) st = b4ScanRevRefl r2 (b4ScanRevRefl r1 st) := by
  match r1 with
  | [] => rfl
  | [b] => simp at h
  | b0 :: b1 :: rest =>
    have hrest : Even rest.length := by
      rcases h with ⟨k, hk⟩
      simp at hk
      exact ⟨k - 1, by omega⟩
    rw [List.cons_append, List.cons_append, b4ScanRevRefl_cons_cons, b4ScanRevRefl_cons_cons]
    exact b4ScanRevRefl_append rest r2 hrest _

theorem baseFourScan_bitsToNat (pre bs : List Bool) (hpre : 1 ≤ bitsToNat pre)
    (heven : Even bs.length) (st : List BTree) :
    baseFourScan (bitsToNat (pre ++ bs)) (st.map BTree.toWord) =
      baseFourScan (bitsToNat pre) ((b4ScanRev bs.reverse st).map BTree.toWord) := by
  rcases heven with ⟨k, hk⟩
  induction k generalizing bs st with
  | zero =>
    have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hbs
    simp [b4ScanRev]
  | succ k ih =>
    have hlen : 2 ≤ bs.length := by omega
    have hsplit : ∃ a b1 b0, bs = a ++ [b1, b0] := by
      have h1 : bs.length ≥ 1 := by omega
      let bs1 := bs.dropLast
      let b0 := bs.getLast (by intro h; simp [h] at hlen)
      have hbs1 : bs = bs1 ++ [b0] := (List.dropLast_append_getLast _).symm
      have hlen1 : bs1.length ≥ 1 := by
        have := congrArg List.length hbs1
        simp at this; omega
      let a := bs1.dropLast
      let b1 := bs1.getLast (by intro h; simp [h] at hlen1)
      have hbs2 : bs1 = a ++ [b1] := (List.dropLast_append_getLast _).symm
      exact ⟨a, b1, b0, by rw [hbs1, hbs2, List.append_assoc]; rfl⟩
    rcases hsplit with ⟨a, b1, b0, rfl⟩
    have hal : a.length = k + k := by simp at hk; omega
    have hval : bitsToNat (pre ++ (a ++ [b1, b0])) =
        4 * bitsToNat (pre ++ a) + ((if b1 then 2 else 0) + (if b0 then 1 else 0)) := by
      rw [← List.append_assoc, bitsToNat_append_pair]
    have hm_pos : 1 ≤ bitsToNat (pre ++ a) := by
      rw [bitsToNat_append]
      have hpow : 1 ≤ 2 ^ a.length := Nat.one_le_two_pow
      nlinarith
    have hd_lt : (if b1 then 2 else 0) + (if b0 then 1 else 0) < 4 := by
      cases b1 <;> cases b0 <;> decide
    have hgt2 : ¬ bitsToNat (pre ++ (a ++ [b1, b0])) ≤ 2 := by omega
    rw [baseFourScan, if_neg hgt2]
    have hdiv : bitsToNat (pre ++ (a ++ [b1, b0])) / 4 = bitsToNat (pre ++ a) := by omega
    have hmod : bitsToNat (pre ++ (a ++ [b1, b0])) % 4 =
        (if b1 then 2 else 0) + (if b0 then 1 else 0) := by omega
    rw [hdiv, hmod, b4StepTree_map_toWord]
    have hrev : (a ++ [b1, b0]).reverse = b0 :: b1 :: a.reverse := by simp
    rw [hrev, b4ScanRev]
    exact ih a (b4StepTree ((if b1 then 2 else 0) + (if b0 then 1 else 0)) st) hal

theorem foldl_reflectionStep (t : BTree) (st : List BTree) :
    (t.bitsInit.reverse.map (fun b => if b then 1 else 0)).foldl reflectionStep
      (OMA.S_oeis_a179776.leaf :: st.map BTree.toWord) =
      (t.reflect :: st).map BTree.toWord := by
  induction t generalizing st with
  | leaf => rfl
  | fork l r ihl ihr =>
    have hrev : (BTree.fork l r).bitsInit.reverse =
        r.bitsInit.reverse ++ [false] ++ l.bitsInit.reverse ++ [true] := by
      simp only [BTree.bitsInit, BTree.bits_eq_bitsInit_append_false]
      simp [List.append_assoc]
    rw [hrev]
    simp only [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ihr st]
    simp only [Bool.false_eq_true, ↓reduceIte, reflectionStep, List.map_cons]
    have h1 := ihl (r.reflect :: st)
    simp only [List.map_cons] at h1
    rw [h1]
    rfl

/-! ## Section 4: Unified Dyck excess lemma and stack locality -/

def scanHeight : ℕ → List Bool → Option ℕ
  | h, [] => some h
  | h, false :: false :: rest => scanHeight (h + 1) rest
  | h, true :: false :: rest => if 1 ≤ h then scanHeight h rest else none
  | h, false :: true :: rest => if 1 ≤ h then scanHeight h rest else none
  | h, true :: true :: rest => if 2 ≤ h then scanHeight (h - 1) rest else none
  | _, _ => none

theorem b4ScanRevRefl_of_scanHeight (rev : List Bool) (pre : List BTree) (h' : ℕ)
    (hsh : scanHeight pre.length rev = some h') :
    ∃ out : List BTree,
      out.length = h' ∧
      (out.map BTree.size).sum = (pre.map BTree.size).sum + rev.length / 2 ∧
      (rev ≠ [] → ∃ l r rest, out = .fork l r :: rest) ∧
      ∀ st, b4ScanRevRefl rev (pre ++ st) = out ++ st := by
  match rev with
  | [] =>
    simp [scanHeight] at hsh
    exact ⟨pre, hsh, by simp, fun h => absurd rfl h, fun _ => rfl⟩
  | [_] =>
    simp [scanHeight] at hsh
  | false :: false :: rest =>
    simp only [scanHeight] at hsh
    have ih := b4ScanRevRefl_of_scanHeight rest (c0 :: pre) h' (by simpa using hsh)
    rcases ih with ⟨out, hlen, hsum, hfork, hscan⟩
    refine ⟨out, hlen, ?_, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons, c0, BTree.size, List.length_cons] at hsum ⊢
      omega
    · intro _
      by_cases hr : rest = []
      · subst hr
        have hout := hscan []
        simp [b4ScanRevRefl, b4ScanLoop, c0] at hout
        exact ⟨.leaf, .leaf, pre, hout.symm⟩
      · exact hfork hr
    · intro st
      simpa [b4ScanRevRefl, b4ScanLoop, b4ScanStep, c0] using hscan st
  | true :: false :: rest =>
    simp only [scanHeight] at hsh
    split_ifs at hsh with h1
    cases pre with
    | nil => simp at h1
    | cons x pre₀ =>
      have ih := b4ScanRevRefl_of_scanHeight rest (.fork x .leaf :: pre₀) h' (by simpa using hsh)
      rcases ih with ⟨out, hlen, hsum, hfork, hscan⟩
      refine ⟨out, hlen, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, BTree.size, List.length_cons] at hsum ⊢
        omega
      · intro _
        by_cases hr : rest = []
        · subst hr
          have hout := hscan []
          simp [b4ScanRevRefl, b4ScanLoop] at hout
          exact ⟨x, .leaf, pre₀, hout.symm⟩
        · exact hfork hr
      · intro st
        simpa [b4ScanRevRefl, b4ScanLoop, b4ScanStep] using hscan st
  | false :: true :: rest =>
    simp only [scanHeight] at hsh
    split_ifs at hsh with h1
    cases pre with
    | nil => simp at h1
    | cons x pre₀ =>
      have ih := b4ScanRevRefl_of_scanHeight rest (.fork .leaf x :: pre₀) h' (by simpa using hsh)
      rcases ih with ⟨out, hlen, hsum, hfork, hscan⟩
      refine ⟨out, hlen, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, BTree.size, List.length_cons] at hsum ⊢
        omega
      · intro _
        by_cases hr : rest = []
        · subst hr
          have hout := hscan []
          simp [b4ScanRevRefl, b4ScanLoop] at hout
          exact ⟨.leaf, x, pre₀, hout.symm⟩
        · exact hfork hr
      · intro st
        simpa [b4ScanRevRefl, b4ScanLoop, b4ScanStep] using hscan st
  | true :: true :: rest =>
    simp only [scanHeight] at hsh
    split_ifs at hsh with h2
    cases pre with
    | nil => simp at h2
    | cons x pre₁ =>
      cases pre₁ with
      | nil => simp at h2
      | cons y pre₀ =>
        have ih := b4ScanRevRefl_of_scanHeight rest (.fork y x :: pre₀) h' (by simpa using hsh)
        rcases ih with ⟨out, hlen, hsum, hfork, hscan⟩
        refine ⟨out, hlen, ?_, ?_, ?_⟩
        · simp only [List.map_cons, List.sum_cons, BTree.size, List.length_cons] at hsum ⊢
          omega
        · intro _
          by_cases hr : rest = []
          · subst hr
            have hout := hscan []
            simp [b4ScanRevRefl, b4ScanLoop] at hout
            exact ⟨y, x, pre₀, hout.symm⟩
          · exact hfork hr
        · intro st
          simpa [b4ScanRevRefl, b4ScanLoop, b4ScanStep] using hscan st

def excess (l : List Bool) : ℤ :=
  (l.count false : ℤ) - (l.count true : ℤ)

@[simp] theorem excess_nil : excess [] = 0 := rfl

@[simp] theorem excess_cons (b : Bool) (l : List Bool) :
    excess (b :: l) = (if b then -1 else 1) + excess l := by
  unfold excess
  cases b <;> simp <;> ring

@[simp] theorem excess_append (l₁ l₂ : List Bool) :
    excess (l₁ ++ l₂) = excess l₁ + excess l₂ := by
  unfold excess
  simp [List.count_append]
  ring

theorem excess_parity (l : List Bool) :
    (l.length : ℤ) + excess l = 2 * (l.count false : ℤ) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    cases b <;> simp <;> linarith

theorem excess_even_of_even_length {l : List Bool} (h : Even l.length) :
    Even (excess l) := by
  rcases h with ⟨k, hk⟩
  have hp := excess_parity l
  refine ⟨(l.count false : ℤ) - k, ?_⟩
  omega

theorem bits_reverse_excess (t : BTree) :
    excess t.bits.reverse = 1 ∧
    ∀ p s, t.bits.reverse = p ++ s → p ≠ [] → 1 ≤ excess p := by
  induction t with
  | leaf =>
    refine ⟨by simp [BTree.bits], ?_⟩
    intro p s h hp
    cases p with
    | nil => exact absurd rfl hp
    | cons b p' =>
      simp [BTree.bits] at h
      rcases h with ⟨rfl, rfl, _⟩
      simp
  | fork l r ihl ihr =>
    have hrev : (BTree.fork l r).bits.reverse = r.bits.reverse ++ l.bits.reverse ++ [true] := by
      simp [BTree.bits, List.append_assoc]
    refine ⟨?_, ?_⟩
    · rw [hrev, excess_append, excess_append, ihr.1, ihl.1]
      simp
    · intro p s h hp
      rw [hrev, List.append_assoc] at h
      rcases List.append_eq_append_iff.mp h with ⟨t, rfl, ht⟩ | ⟨t, hr_eq, _⟩
      · by_cases ht0 : t = []
        · subst ht0; simp [ihr.1]
        · rcases List.append_eq_append_iff.mp ht with ⟨u, rfl, hu⟩ | ⟨u, hl_eq, _⟩
          · cases u with
            | nil => simp [ihr.1, ihl.1]
            | cons b u' =>
              simp at hu
              rcases hu with ⟨rfl, rfl, _⟩
              simp [ihr.1, ihl.1]
          · have h2 := ihl.2 t u hl_eq ht0
            simp [ihr.1]; omega
      · exact ihr.2 p t hr_eq hp

theorem scanHeight_of_excess (h : ℕ) (rev : List Bool) (heven : Even rev.length)
    (hpre : ∀ p s, rev = p ++ s → Even p.length → p ≠ [] → 2 ≤ 2 * (h : ℤ) + excess p) :
    ∃ h' : ℕ, scanHeight h rev = some h' ∧ 2 * (h' : ℤ) = 2 * (h : ℤ) + excess rev := by
  rcases heven with ⟨k, hk⟩
  induction k generalizing h rev with
  | zero =>
    have hr : rev = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hr
    exact ⟨h, rfl, by simp⟩
  | succ k ih =>
    match rev with
    | [] => simp at hk
    | [_] => simp at hk; omega
    | b0 :: b1 :: rest =>
      have hrest_len : rest.length = k + k := by simp at hk; omega
      have hpair : 2 ≤ 2 * (h : ℤ) + excess [b0, b1] :=
        hpre [b0, b1] rest rfl ⟨1, rfl⟩ (by simp)
      cases b0 <;> cases b1
      · -- false, false
        have hsub : ∀ p s, rest = p ++ s → Even p.length → p ≠ [] →
            2 ≤ 2 * ((h + 1 : ℕ) : ℤ) + excess p := by
          intro p s hps hp_ev hp_ne
          have hfull := hpre (false :: false :: p) s (by simp [hps])
            (by rcases hp_ev with ⟨j, hj⟩; exact ⟨j + 1, by simp [hj]; omega⟩) (by simp)
          simp at hfull
          omega
        rcases ih (h + 1) rest hsub hrest_len with ⟨h', hsh, heq⟩
        exact ⟨h', by simpa [scanHeight] using hsh, by simp at heq ⊢; omega⟩
      · -- false, true
        have h1 : 1 ≤ h := by simp at hpair; omega
        have hsub : ∀ p s, rest = p ++ s → Even p.length → p ≠ [] →
            2 ≤ 2 * (h : ℤ) + excess p := by
          intro p s hps hp_ev hp_ne
          have hfull := hpre (false :: true :: p) s (by simp [hps])
            (by rcases hp_ev with ⟨j, hj⟩; exact ⟨j + 1, by simp [hj]; omega⟩) (by simp)
          simp at hfull
          omega
        rcases ih h rest hsub hrest_len with ⟨h', hsh, heq⟩
        exact ⟨h', by simpa [scanHeight, h1] using hsh, by simp at heq ⊢; omega⟩
      · -- true, false
        have h1 : 1 ≤ h := by simp at hpair; omega
        have hsub : ∀ p s, rest = p ++ s → Even p.length → p ≠ [] →
            2 ≤ 2 * (h : ℤ) + excess p := by
          intro p s hps hp_ev hp_ne
          have hfull := hpre (true :: false :: p) s (by simp [hps])
            (by rcases hp_ev with ⟨j, hj⟩; exact ⟨j + 1, by simp [hj]; omega⟩) (by simp)
          simp at hfull
          omega
        rcases ih h rest hsub hrest_len with ⟨h', hsh, heq⟩
        exact ⟨h', by simpa [scanHeight, h1] using hsh, by simp at heq ⊢; omega⟩
      · -- true, true
        have h2 : 2 ≤ h := by simp at hpair; omega
        have hsub : ∀ p s, rest = p ++ s → Even p.length → p ≠ [] →
            2 ≤ 2 * ((h - 1 : ℕ) : ℤ) + excess p := by
          intro p s hps hp_ev hp_ne
          have hfull := hpre (true :: true :: p) s (by simp [hps])
            (by rcases hp_ev with ⟨j, hj⟩; exact ⟨j + 1, by simp [hj]; omega⟩) (by simp)
          simp at hfull
          omega
        rcases ih (h - 1) rest hsub hrest_len with ⟨h', hsh, heq⟩
        exact ⟨h', by simpa [scanHeight, h2] using hsh, by simp at heq ⊢; omega⟩

/-! ### Four corollaries of `scanHeight_of_excess` -/

theorem scanHeight_bitsInit_rev (B : BTree) :
    scanHeight 1 B.bitsInit.reverse = some 1 := by
  have hev : Even B.bitsInit.reverse.length := ⟨B.size, by simp; omega⟩
  have hrev : B.bits.reverse = false :: B.bitsInit.reverse := by
    rw [BTree.bits_eq_bitsInit_append_false]; simp
  have hex : excess B.bitsInit.reverse = 0 := by
    have h1 := (bits_reverse_excess B).1
    rw [hrev, excess_cons] at h1
    simp at h1; omega
  rcases scanHeight_of_excess 1 B.bitsInit.reverse hev (by
    intro p s hps _ _
    have h1 := (bits_reverse_excess B).2 (false :: p) s (by rw [hrev, hps]; rfl) (by simp)
    simp at h1; omega) with ⟨h', hsh, heq⟩
  have : h' = 1 := by omega
  subst this
  exact hsh

theorem scanHeight_bitsTail_rev (l r : BTree) :
    scanHeight 0 (BTree.fork l r).bits.tail.reverse = some 1 := by
  set A := BTree.fork l r
  have hev : Even A.bits.tail.reverse.length := ⟨A.size, by simp [A, BTree.bits, BTree.size]; omega⟩
  have hrev : A.bits.reverse = A.bits.tail.reverse ++ [true] := by
    simp [A, BTree.bits]
  have hex : excess A.bits.tail.reverse = 2 := by
    have h1 := (bits_reverse_excess A).1
    rw [hrev, excess_append] at h1
    simp at h1; omega
  rcases scanHeight_of_excess 0 A.bits.tail.reverse hev (by
    intro p s hps hp_ev hp_ne
    have h1 := (bits_reverse_excess A).2 p (s ++ [true]) (by rw [hrev, hps, List.append_assoc]) hp_ne
    rcases excess_even_of_even_length hp_ev with ⟨j, hj⟩
    omega) with ⟨h', hsh, heq⟩
  have : h' = 1 := by omega
  subst this
  exact hsh

theorem scanHeight_bits_append_false_rev (Y : BTree) :
    scanHeight 0 (Y.bits ++ [false]).reverse = some 1 := by
  have hrev : (Y.bits ++ [false]).reverse = false :: Y.bits.reverse := by simp
  rw [hrev]
  have hev : Even (false :: Y.bits.reverse).length := ⟨Y.size + 1, by simp; omega⟩
  have hex : excess (false :: Y.bits.reverse) = 2 := by
    simp [(bits_reverse_excess Y).1]
  rcases scanHeight_of_excess 0 (false :: Y.bits.reverse) hev (by
    intro p s hps hp_ev hp_ne
    cases p with
    | nil => exact absurd rfl hp_ne
    | cons b p' =>
      simp only [List.cons_append, List.cons.injEq] at hps
      rcases hps with ⟨rfl, hps'⟩
      have hp'_ne : p' ≠ [] := by
        intro hnil
        subst hnil
        rcases hp_ev with ⟨j, hj⟩
        simp at hj; omega
      have h1 := (bits_reverse_excess Y).2 p' s hps' hp'_ne
      simp; omega) with ⟨h', hsh, heq⟩
  have : h' = 1 := by omega
  subst this
  exact hsh

theorem scanHeight_false_cons_bits_rev (W : BTree) :
    scanHeight 0 (false :: W.bits).reverse = some 1 := by
  have hrev : (false :: W.bits).reverse = W.bits.reverse ++ [false] := by simp
  rw [hrev]
  have hev : Even (W.bits.reverse ++ [false]).length := ⟨W.size + 1, by simp; omega⟩
  have hex : excess (W.bits.reverse ++ [false]) = 2 := by
    simp [(bits_reverse_excess W).1]
  rcases scanHeight_of_excess 0 (W.bits.reverse ++ [false]) hev (by
    intro p s hps hp_ev hp_ne
    rcases List.append_eq_append_iff.mp hps with ⟨u, rfl, hu⟩ | ⟨u, hw, _⟩
    · cases u with
      | nil =>
        rcases hp_ev with ⟨j, hj⟩
        simp [BTree.bits_length] at hj
        omega
      | cons b u' =>
        simp at hu
        rcases hu with ⟨rfl, rfl, _⟩
        simp [(bits_reverse_excess W).1]
    · have h1 := (bits_reverse_excess W).2 p u hw hp_ne
      rcases excess_even_of_even_length hp_ev with ⟨j, hj⟩
      omega) with ⟨h', hsh, heq⟩
  have : h' = 1 := by omega
  subst this
  exact hsh

/-! ## Section 5: `map1`, `map2`, and decoupled `rowStep` recurrence -/

def map1 : BTree → BTree
  | .leaf => .leaf
  | .fork l r => (b4ScanRevRefl (BTree.bitsRevAcc r (BTree.bitsRevAcc l [])) []).headD .leaf

def map2 (t : BTree) : BTree :=
  (b4ScanRevRefl (t.bitsRevAcc []).tail [c0]).headD .leaf

theorem map1_scan_eq (l r : BTree) (st : List BTree) :
    b4ScanRevRefl (BTree.fork l r).bits.tail.reverse st = map1 (.fork l r) :: st := by
  rcases b4ScanRevRefl_of_scanHeight (BTree.fork l r).bits.tail.reverse [] 1
    (scanHeight_bitsTail_rev l r) with ⟨out, hlen, _, _, hscan⟩
  cases out with
  | nil => simp at hlen
  | cons t rest =>
    cases rest with
    | cons _ _ => simp at hlen
    | nil =>
      have h0 := hscan []
      simp only [List.append_nil] at h0
      have hm : map1 (.fork l r) = t := by
        simp only [map1, ← BTree.bits_tail_reverse_fork, h0, List.headD_cons]
      rw [hm]
      simpa using hscan st

theorem map1_size (l r : BTree) : (map1 (.fork l r)).size = (BTree.fork l r).size := by
  rcases b4ScanRevRefl_of_scanHeight (BTree.fork l r).bits.tail.reverse [] 1
    (scanHeight_bitsTail_rev l r) with ⟨out, hlen, hsum, _, hscan⟩
  cases out with
  | nil => simp at hlen
  | cons t rest =>
    cases rest with
    | cons _ _ => simp at hlen
    | nil =>
      have h0 := hscan []
      simp only [List.append_nil] at h0
      have hm : map1 (.fork l r) = t := by
        simp only [map1, ← BTree.bits_tail_reverse_fork, h0, List.headD_cons]
      rw [hm]
      simp [BTree.bits, BTree.size] at hsum ⊢
      omega

theorem map2_scan_eq (B : BTree) (st : List BTree) :
    b4ScanRevRefl B.bitsInit.reverse (c0 :: st) = map2 B :: st := by
  rcases b4ScanRevRefl_of_scanHeight B.bitsInit.reverse [c0] 1
    (scanHeight_bitsInit_rev B) with ⟨out, hlen, _, _, hscan⟩
  cases out with
  | nil => simp at hlen
  | cons t rest =>
    cases rest with
    | cons _ _ => simp at hlen
    | nil =>
      have h0 := hscan []
      simp only [List.append_nil] at h0
      have hm : map2 B = t := by
        simp only [map2, ← BTree.bitsInit_reverse_eq_tail, h0, List.headD_cons]
      rw [hm]
      simpa using hscan st

theorem map2_size (B : BTree) : (map2 B).size = B.size + 1 := by
  rcases b4ScanRevRefl_of_scanHeight B.bitsInit.reverse [c0] 1
    (scanHeight_bitsInit_rev B) with ⟨out, hlen, hsum, _, hscan⟩
  cases out with
  | nil => simp at hlen
  | cons t rest =>
    cases rest with
    | cons _ _ => simp at hlen
    | nil =>
      have h0 := hscan []
      simp only [List.append_nil] at h0
      have hm : map2 B = t := by
        simp only [map2, ← BTree.bitsInit_reverse_eq_tail, h0, List.headD_cons]
      rw [hm]
      simp [c0, BTree.size] at hsum ⊢
      omega

theorem rowStep_encodePair (A B : BTree) (hA : A ≠ .leaf) :
    rowStep (encodePair A B) = encodePair (map2 B) (map1 A) := by
  cases A with
  | leaf => exact absurd rfl hA
  | fork Al Ar =>
    set A := BTree.fork Al Ar
    have hbits : encodePair A B / 2 =
        bitsToNat ([true] ++ ([true, true] ++ A.bits.tail ++ B.bitsInit)) := by
      rw [encodePair_eq_bitsToNat, BTree.bits_eq_bitsInit_append_false B]
      have : true :: true :: (A.bits ++ (B.bitsInit ++ [false])) =
          ([true] ++ ([true, true] ++ A.bits.tail ++ B.bitsInit)) ++ [false] := by
        simp [A, BTree.bits, List.append_assoc]
      rw [this, bitsToNat_append_false]
      omega
    have hev : Even ([true, true] ++ A.bits.tail ++ B.bitsInit).length := by
      refine ⟨1 + A.size + B.size, ?_⟩
      simp [A, BTree.bits, BTree.size]; omega
    have hscan_refl :
        b4ScanRevRefl ([true, true] ++ A.bits.tail ++ B.bitsInit).reverse [c0] =
          [BTree.fork (map2 B) (map1 A)] := by
      have hrev : ([true, true] ++ A.bits.tail ++ B.bitsInit).reverse =
          B.bitsInit.reverse ++ A.bits.tail.reverse ++ [true, true] := by
        simp [List.append_assoc]
      rw [hrev]
      rw [b4ScanRevRefl_append _ [true, true] (by
        refine ⟨B.size + A.size, ?_⟩; simp [A, BTree.bits, BTree.size]; omega)]
      rw [b4ScanRevRefl_append B.bitsInit.reverse A.bits.tail.reverse ⟨B.size, by simp; omega⟩]
      rw [map2_scan_eq B [], map1_scan_eq Al Ar [map2 B]]
      rfl
    have hscan_tree :
        b4ScanRev ([true, true] ++ A.bits.tail ++ B.bitsInit).reverse [c0] =
          [(BTree.fork (map2 B) (map1 A)).reflect] := by
      have h := b4ScanRev_map_reflect ([true, true] ++ A.bits.tail ++ B.bitsInit).reverse [c0]
      have hc0 : ([c0] : List BTree).map BTree.reflect = [c0] := rfl
      rw [hc0, hscan_refl] at h
      have h2 := congrArg (List.map BTree.reflect) h
      simpa only [List.map_map, Function.comp_def, BTree.reflect_involutive,
                  List.map_id', List.map_cons, List.map_nil] using h2
    have hbase :
        baseFourScan (encodePair A B / 2) [OMA.S_oeis_a179776.fork OMA.S_oeis_a179776.leaf OMA.S_oeis_a179776.leaf] =
          [(BTree.fork (map2 B) (map1 A)).reflect.toWord] := by
      have hc0w : [OMA.S_oeis_a179776.fork OMA.S_oeis_a179776.leaf OMA.S_oeis_a179776.leaf] =
          ([c0] : List BTree).map BTree.toWord := rfl
      rw [hbits, hc0w, baseFourScan_bitsToNat [true] _ (by simp) hev [c0], hscan_tree]
      simp [baseFourScan]
    unfold rowStep
    rw [hbase]
    simp only [List.headD_cons]
    set T := (BTree.fork (map2 B) (map1 A)).reflect
    have hrem : T.toWord.bits / 2 = bitsToNat T.bitsInit := toWord_bits_div_two T
    have hT_fork : T = BTree.fork (map1 A).reflect (map2 B).reflect := rfl
    have hdig1 : Nat.digits 2 (T.toWord.bits / 2) =
        T.bitsInit.reverse.map (fun b => if b then 1 else 0) := by
      rw [hrem, hT_fork]
      simpa [BTree.bitsInit] using
        digits_bitsToNat_cons_true ((map1 A).reflect.bits ++ (map2 B).reflect.bitsInit)
    rw [hdig1]
    have href_fold : (T.bitsInit.reverse.map (fun b => if b then 1 else 0)).foldl reflectionStep
        [OMA.S_oeis_a179776.leaf] = [(BTree.fork (map2 B) (map1 A)).toWord] := by
      have h := foldl_reflectionStep T []
      simpa [T] using h
    rw [href_fold]
    simp only [List.headD_cons]
    have href_bits : (BTree.fork (map2 B) (map1 A)).toWord.bits / 2 =
        bitsToNat (BTree.fork (map2 B) (map1 A)).bitsInit :=
      toWord_bits_div_two (BTree.fork (map2 B) (map1 A))
    have hdig2 : (Nat.digits 2 ((BTree.fork (map2 B) (map1 A)).toWord.bits / 2)).length =
        2 * ((map2 B).size + (map1 A).size) + 2 := by
      rw [href_bits]
      have hd := congrArg List.length (digits_bitsToNat_cons_true ((map2 B).bits ++ (map1 A).bitsInit))
      simp [BTree.bitsInit, BTree.bits_length, BTree.bitsInit_length] at hd ⊢
      omega
    rw [hdig2]
    rfl

/-! ## Section 6: Sequences `U`, `V`, and exact formula for `entry` -/

def V : ℕ → BTree
  | 0 => .leaf
  | m + 1 => map1 (map2 (V m))

def U : ℕ → BTree
  | 0 => .leaf
  | m + 1 => map2 (V m)

theorem V_succ (m : ℕ) : V (m + 1) = map1 (U (m + 1)) := rfl
theorem U_succ (m : ℕ) : U (m + 1) = map2 (V m) := rfl

theorem size_V_and_U (m : ℕ) : (V m).size = m ∧ (U (m + 1)).size = m + 1 := by
  induction m with
  | zero =>
    exact ⟨rfl, by simp [U, V, map2_size, BTree.size]⟩
  | succ m ih =>
    have hU : (U (m + 1)).size = m + 1 := ih.2
    have hU_ne : U (m + 1) ≠ .leaf := by
      intro h; rw [h] at hU; simp [BTree.size] at hU
    have hV : (V (m + 1)).size = m + 1 := by
      rw [V_succ]
      cases h : U (m + 1) with
      | leaf => exact absurd h hU_ne
      | fork l r => rw [map1_size, ← h, hU]
    exact ⟨hV, by rw [U_succ, map2_size, hV]⟩

theorem size_V (m : ℕ) : (V m).size = m := (size_V_and_U m).1
theorem size_U (m : ℕ) (hm : 1 ≤ m) : (U m).size = m := by
  cases m with
  | zero => omega
  | succ m => exact (size_V_and_U m).2

theorem U_ne_leaf (m : ℕ) (hm : 1 ≤ m) : U m ≠ .leaf := by
  intro h
  have hs := size_U m hm
  rw [h] at hs
  simp [BTree.size] at hs
  omega

theorem rowStep_44 : rowStep 44 = encodePair (U 2) (V 0) := by
  have h1 : rowStep 44 = 232 := by
    unfold rowStep
    have hb : baseFourScan (44 / 2)
        [OMA.S_oeis_a179776.fork OMA.S_oeis_a179776.leaf OMA.S_oeis_a179776.leaf] =
        [OMA.S_oeis_a179776.fork OMA.S_oeis_a179776.leaf
          (OMA.S_oeis_a179776.fork
            (OMA.S_oeis_a179776.fork OMA.S_oeis_a179776.leaf OMA.S_oeis_a179776.leaf)
            OMA.S_oeis_a179776.leaf)] := by
      rw [show (44 / 2 : ℕ) = 22 by norm_num]
      rw [baseFourScan]; simp only [show ¬ (22 ≤ 2) by omega, ↓reduceIte]
      rw [show (22 / 4 : ℕ) = 5 by norm_num, show (22 % 4 : ℕ) = 2 by norm_num]
      simp only [baseFourStep]
      rw [baseFourScan]; simp only [show ¬ (5 ≤ 2) by omega, ↓reduceIte]
      rw [show (5 / 4 : ℕ) = 1 by norm_num, show (5 % 4 : ℕ) = 1 by norm_num]
      simp only [baseFourStep]
      rw [baseFourScan]; simp
    rw [hb]
    norm_num [reflectionStep, OMA.S_oeis_a179776.fork, OMA.S_oeis_a179776.leaf]
  have h2 : encodePair (U 2) (V 0) = 232 := by decide
  rw [h1, h2]

theorem rowStep_iter_pair (m : ℕ) (hm : 1 ≤ m) :
    (rowStep^[2 * m - 1]) 44 = encodePair (U (m + 1)) (V (m - 1)) ∧
    (rowStep^[2 * m]) 44 = encodePair (U m) (V (m + 1)) := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have h1 : (rowStep^[1]) 44 = encodePair (U 2) (V 0) := by
        simpa using rowStep_44
      have h2 : (rowStep^[2]) 44 = encodePair (U 1) (V 2) := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', h1,
            rowStep_encodePair _ _ (U_ne_leaf 2 (by omega))]
        rfl
      exact ⟨h1, h2⟩
    | succ k' =>
      rcases ih (by omega) with ⟨_, heven⟩
      have hodd : (rowStep^[2 * (k' + 2) - 1]) 44 = encodePair (U (k' + 3)) (V (k' + 1)) := by
        rw [show 2 * (k' + 2) - 1 = (2 * (k' + 1)) + 1 by omega,
            Function.iterate_succ_apply', heven,
            rowStep_encodePair _ _ (U_ne_leaf (k' + 1) (by omega))]
        rfl
      have heven' : (rowStep^[2 * (k' + 2)]) 44 = encodePair (U (k' + 2)) (V (k' + 3)) := by
        rw [show 2 * (k' + 2) = (2 * (k' + 2) - 1) + 1 by omega,
            Function.iterate_succ_apply', hodd,
            rowStep_encodePair _ _ (U_ne_leaf (k' + 3) (by omega))]
        rfl
      exact ⟨hodd, heven'⟩

def thirdFromLast (t : BTree) : Bool :=
  (t.bitsRevAcc []).getD 2 false

theorem entry_eq_thirdFromLast (n : ℕ) (hn : 1 ≤ n) :
    entry n = thirdFromLast (U (2 * n)) := by
  unfold entry
  dsimp only
  have hrow : 4 * n - 2 - 1 = 2 * (2 * n - 1) - 1 := by omega
  have hiter := (rowStep_iter_pair (2 * n - 1) (by omega)).1
  have hidx1 : 2 * n - 1 + 1 = 2 * n := by omega
  have hidx2 : 2 * n - 1 - 1 = 2 * n - 2 := by omega
  rw [hrow, hiter, hidx1, hidx2, encodePair_eq_bitsToNat, testBit_bitsToNat]
  have hrev : (true :: true :: ((U (2 * n)).bits ++ (V (2 * n - 2)).bits)).reverse =
      (V (2 * n - 2)).bits.reverse ++ ((U (2 * n)).bits.reverse ++ [true, true]) := by
    simp [List.append_assoc]
  rw [hrev]
  have hlenV : (V (2 * n - 2)).bits.reverse.length = 4 * n - 3 := by
    simp [BTree.bits_length, size_V]; omega
  have hidx : 4 * n - 2 + 1 = (V (2 * n - 2)).bits.reverse.length + 2 := by omega
  rw [hidx]
  have hgetD_append_right : ∀ (l₁ l₂ : List Bool) (k : ℕ),
      (l₁ ++ l₂).getD (l₁.length + k) false = l₂.getD k false := by
    intro l₁ l₂ k
    induction l₁ with
    | nil => simp
    | cons a l₁ ih => simpa [Nat.succ_add] using ih
  rw [hgetD_append_right]
  have hlenU : 3 ≤ (U (2 * n)).bits.reverse.length := by
    simp [BTree.bits_length, size_U (2 * n) (by omega)]; omega
  have hgetD_append_left : ∀ (l₁ l₂ : List Bool) (k : ℕ), k < l₁.length →
      (l₁ ++ l₂).getD k false = l₁.getD k false := by
    intro l₁ l₂ k hk
    induction l₁ generalizing k with
    | nil => simp at hk
    | cons a l₁ ih =>
      cases k with
      | zero => rfl
      | succ k' =>
        simp only [List.cons_append, List.getD_cons_succ]
        exact ih k' (by simp at hk; omega)
  rw [hgetD_append_left _ _ 2 (by omega)]
  simp [thirdFromLast, BTree.bitsRevAcc_nil]

/-! ## Section 7: Closed 4-step invariant from `m = 330` -/

def c1 : BTree := .fork .leaf (.fork c0 .leaf)
def c2 : BTree := .fork (.fork .leaf c0) .leaf
def c3 : BTree := .fork c0 (.fork c0 .leaf)

def IsUe (T : BTree) : Prop :=
  ∃ X, X ≠ .leaf ∧ T = .fork .leaf (.fork c0 (.fork (.fork X c0) c0))

def IsVe (T : BTree) : Prop :=
  ∃ Y, T = .fork (.fork .leaf (.fork (.fork c1 Y) .leaf)) .leaf

def IsUo (T : BTree) : Prop :=
  ∃ Z, Z ≠ .leaf ∧ T = .fork c0 (.fork (.fork Z c2) .leaf)

def IsVo (T : BTree) : Prop :=
  ∃ W, T = .fork .leaf (.fork (.fork c3 W) .leaf)

theorem step_Ue_to_Ve {T : BTree} (h : IsUe T) : IsVe (map1 T) := by
  rcases h with ⟨X, hX, rfl⟩
  cases X with
  | leaf => exact absurd rfl hX
  | fork Xl Xr =>
    set X := BTree.fork Xl Xr
    have hsplit : (BTree.fork .leaf (.fork c0 (.fork (.fork X c0) c0))).bits.tail.reverse =
        [false, false, true, false, false, true] ++
          X.bits.tail.reverse ++
          [true, true, true, false, false, true, true, false] := by
      simp [X, c0, BTree.bits, List.append_assoc]
    have hmap : map1 (.fork .leaf (.fork c0 (.fork (.fork X c0) c0))) =
        (b4ScanRevRefl (BTree.fork .leaf (.fork c0 (.fork (.fork X c0) c0))).bits.tail.reverse []).headD .leaf := by
      simp only [map1, ← BTree.bits_tail_reverse_fork]
    rw [hmap, hsplit]
    rw [b4ScanRevRefl_append _ _ (by
      refine ⟨3 + X.size, ?_⟩; simp [X, BTree.bits, BTree.size]; omega)]
    rw [b4ScanRevRefl_append [false, false, true, false, false, true] _ ⟨3, rfl⟩]
    have h1 : b4ScanRevRefl [false, false, true, false, false, true] [] = [c1] := rfl
    rw [h1, map1_scan_eq Xl Xr [c1]]
    exact ⟨map1 X, rfl⟩

theorem step_Ve_to_Uo {T : BTree} (h : IsVe T) : IsUo (map2 T) := by
  rcases h with ⟨Y, rfl⟩
  have hsplit : (BTree.fork (.fork .leaf (.fork (.fork c1 Y) .leaf)) .leaf).bitsInit.reverse =
      (Y.bits ++ [false]).reverse ++
        [false, false, false, true, true, false, true, true, true, false, true, true] := by
    simp [c1, c0, BTree.bits, BTree.bitsInit, List.append_assoc]
  have hmap : map2 (.fork (.fork .leaf (.fork (.fork c1 Y) .leaf)) .leaf) =
      (b4ScanRevRefl (BTree.fork (.fork .leaf (.fork (.fork c1 Y) .leaf)) .leaf).bitsInit.reverse [c0]).headD .leaf := by
    simp only [map2, ← BTree.bitsInit_reverse_eq_tail]
  rw [hmap, hsplit]
  rw [b4ScanRevRefl_append (Y.bits ++ [false]).reverse _ ⟨Y.size + 1, by simp; omega⟩]
  rcases b4ScanRevRefl_of_scanHeight (Y.bits ++ [false]).reverse [] 1
    (scanHeight_bits_append_false_rev Y) with ⟨out, hlen, _, hfork, hscan⟩
  rcases hfork (by simp) with ⟨Zl, Zr, rest, hout⟩
  subst hout
  cases rest with
  | cons _ _ => simp at hlen
  | nil =>
    have hY := hscan [c0]
    simp only [List.nil_append, List.singleton_append] at hY
    rw [hY]
    exact ⟨.fork Zl Zr, by simp, rfl⟩

theorem step_Uo_to_Vo {T : BTree} (h : IsUo T) : IsVo (map1 T) := by
  rcases h with ⟨Z, hZ, rfl⟩
  cases Z with
  | leaf => exact absurd rfl hZ
  | fork Zl Zr =>
    set Z := BTree.fork Zl Zr
    have hsplit : (BTree.fork c0 (.fork (.fork Z c2) .leaf)).bits.tail.reverse =
        [false, false, false, false, true, false, true, true] ++
          Z.bits.tail.reverse ++
          [true, true, true, false, false, true] := by
      simp [Z, c2, c0, BTree.bits, List.append_assoc]
    have hmap : map1 (.fork c0 (.fork (.fork Z c2) .leaf)) =
        (b4ScanRevRefl (BTree.fork c0 (.fork (.fork Z c2) .leaf)).bits.tail.reverse []).headD .leaf := by
      simp only [map1, ← BTree.bits_tail_reverse_fork]
    rw [hmap, hsplit]
    rw [b4ScanRevRefl_append _ _ (by
      refine ⟨4 + Z.size, ?_⟩; simp [Z, BTree.bits, BTree.size]; omega)]
    rw [b4ScanRevRefl_append [false, false, false, false, true, false, true, true] _ ⟨4, rfl⟩]
    have h1 : b4ScanRevRefl [false, false, false, false, true, false, true, true] [] = [c3] := rfl
    rw [h1, map1_scan_eq Zl Zr [c3]]
    exact ⟨map1 Z, rfl⟩

theorem step_Vo_to_Ue {T : BTree} (h : IsVo T) : IsUe (map2 T) := by
  rcases h with ⟨W, rfl⟩
  have hsplit : (BTree.fork .leaf (.fork (.fork c3 W) .leaf)).bitsInit.reverse =
      (false :: W.bits).reverse ++
        [false, false, true, true, false, false, true, true, true, true, false, true] := by
    simp [c3, c0, BTree.bits, BTree.bitsInit, List.append_assoc]
  have hmap : map2 (.fork .leaf (.fork (.fork c3 W) .leaf)) =
      (b4ScanRevRefl (BTree.fork .leaf (.fork (.fork c3 W) .leaf)).bitsInit.reverse [c0]).headD .leaf := by
    simp only [map2, ← BTree.bitsInit_reverse_eq_tail]
  rw [hmap, hsplit]
  rw [b4ScanRevRefl_append (false :: W.bits).reverse _ ⟨W.size + 1, by simp; omega⟩]
  rcases b4ScanRevRefl_of_scanHeight (false :: W.bits).reverse [] 1
    (scanHeight_false_cons_bits_rev W) with ⟨out, hlen, _, hfork, hscan⟩
  rcases hfork (by simp) with ⟨Xl, Xr, rest, hout⟩
  subst hout
  cases rest with
  | cons _ _ => simp at hlen
  | nil =>
    have hW := hscan [c0]
    simp only [List.nil_append, List.singleton_append] at hW
    rw [hW]
    exact ⟨.fork Xl Xr, by simp, rfl⟩

theorem U_even_IsUe (m : ℕ) (h : IsUe (U m)) (hm : 1 ≤ m) :
    IsUe (U (m + 2)) := by
  cases m with
  | zero => omega
  | succ m =>
    have h1 : IsVe (V (m + 1)) := step_Ue_to_Ve h
    have h2 : IsUo (U (m + 2)) := step_Ve_to_Uo h1
    have h3 : IsVo (V (m + 2)) := step_Uo_to_Vo h2
    exact step_Vo_to_Ue h3

theorem U_330_plus_IsUe (h330 : IsUe (U 330)) (k : ℕ) :
    IsUe (U (330 + 2 * k)) := by
  induction k with
  | zero => simpa using h330
  | succ k ih =>
    have h := U_even_IsUe (330 + 2 * k) ih (by omega)
    simpa [Nat.mul_add, Nat.add_assoc] using h

theorem thirdFromLast_of_IsUe {T : BTree} (h : IsUe T) :
    thirdFromLast T = true := by
  rcases h with ⟨X, _, rfl⟩
  simp [thirdFromLast, BTree.bitsRevAcc, c0]

/-! ## Section 8: Fast single-pass finite verification (`n = 1 .. 165`) -/

def isUeBool : BTree → Bool
  | .fork .leaf (.fork t1 (.fork (.fork x t2) t3)) =>
      decide (t1 = c0) && decide (t2 = c0) && decide (t3 = c0) && decide (x ≠ .leaf)
  | _ => false

theorem isUe_of_isUeBool {T : BTree} (h : isUeBool T = true) : IsUe T := by
  cases T with
  | leaf => simp [isUeBool] at h
  | fork a b =>
    cases a with
    | fork _ _ => simp [isUeBool] at h
    | leaf =>
      cases b with
      | leaf => simp [isUeBool] at h
      | fork t1 b2 =>
        cases b2 with
        | leaf => simp [isUeBool] at h
        | fork b3 t3 =>
          cases b3 with
          | leaf => simp [isUeBool] at h
          | fork x t2 =>
            simp only [isUeBool, Bool.and_eq_true, decide_eq_true_eq] at h
            rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hx⟩
            exact ⟨x, hx, rfl⟩

theorem thirdFromLast_of_fork_bits {l r : BTree} {b0 b1 b2 : Bool} {rest : List Bool}
    (h : BTree.bitsRevAcc r (BTree.bitsRevAcc l []) = b0 :: b1 :: b2 :: rest) :
    thirdFromLast (.fork l r) = b2 := by
  unfold thirdFromLast
  rw [BTree.bitsRevAcc_nil]
  have hrev : (BTree.fork l r).bits.reverse = (BTree.fork l r).bits.tail.reverse ++ [true] := by
    simp [BTree.bits]
  rw [hrev, BTree.bits_tail_reverse_fork, h]
  rfl

def runCheck : ℕ → BTree → ℕ → Bool → Bool
  | 0, v, cnt, last =>
      match map2 v with
      | .leaf => false
      | .fork l r =>
          match BTree.bitsRevAcc r (BTree.bitsRevAcc l []) with
          | b0 :: b1 :: b2 :: rest =>
              (last == false) && (cnt == 108) && (b2 == true) &&
              isUeBool (map2 (map1 (map2 ((b4ScanRevRefl (b0 :: b1 :: b2 :: rest) []).headD .leaf))))
          | _ => false
  | k + 1, v, cnt, _ =>
      match map2 v with
      | .leaf => false
      | .fork l r =>
          match BTree.bitsRevAcc r (BTree.bitsRevAcc l []) with
          | b0 :: b1 :: b2 :: rest =>
              runCheck k
                (map1 (map2 ((b4ScanRevRefl (b0 :: b1 :: b2 :: rest) []).headD .leaf)))
                (if b2 then cnt else cnt + 1)
                b2
          | _ => false

theorem runCheck_spec (k j cnt : ℕ) (last : Bool)
    (h : runCheck k (V (2 * j + 1)) cnt last = true) :
    cnt + ((List.range k).map (fun i => thirdFromLast (U (2 * (j + i + 1))))).count false = 108 ∧
    (if k = 0 then last else thirdFromLast (U (2 * (j + k)))) = false ∧
    thirdFromLast (U (2 * (j + k + 1))) = true ∧
    IsUe (U (2 * (j + k + 2))) := by
  induction k generalizing j cnt last with
  | zero =>
    simp only [runCheck] at h
    have hu : map2 (V (2 * j + 1)) = U (2 * j + 2) := rfl
    rw [hu] at h
    cases hU : U (2 * j + 2) with
    | leaf => rw [hU] at h; simp at h
    | fork l r =>
      rw [hU] at h
      dsimp only at h
      cases hbs : BTree.bitsRevAcc r (BTree.bitsRevAcc l []) with
      | nil => rw [hbs] at h; simp at h
      | cons b0 r1 =>
        cases r1 with
        | nil => rw [hbs] at h; simp at h
        | cons b1 r2 =>
          cases r2 with
          | nil => rw [hbs] at h; simp at h
          | cons b2 rest =>
            rw [hbs] at h
            dsimp only at h
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            rcases h with ⟨⟨⟨hlast, hcnt⟩, hb2⟩, hue⟩
            have h3 : thirdFromLast (U (2 * (j + 0 + 1))) = b2 := by
              have hidx : 2 * (j + 0 + 1) = 2 * j + 2 := by omega
              rw [hidx, hU]
              exact thirdFromLast_of_fork_bits hbs
            have hv : (b4ScanRevRefl (b0 :: b1 :: b2 :: rest) []).headD .leaf = V (2 * j + 2) := by
              rw [← hbs]
              change map1 (.fork l r) = V (2 * j + 2)
              rw [← hU]
              rfl
            have hu2 : map2 (map1 (map2 ((b4ScanRevRefl (b0 :: b1 :: b2 :: rest) []).headD .leaf))) =
                U (2 * (j + 0 + 2)) := by
              rw [hv]
              have hidx : 2 * (j + 0 + 2) = 2 * j + 4 := by omega
              rw [hidx]
              rfl
            rw [hu2] at hue
            exact ⟨by simpa using hcnt, by simpa using hlast,
              by rw [thirdFromLast_of_fork_bits hbs, hb2], isUe_of_isUeBool hue⟩
  | succ k ih =>
    simp only [runCheck] at h
    have hu : map2 (V (2 * j + 1)) = U (2 * j + 2) := rfl
    rw [hu] at h
    cases hU : U (2 * j + 2) with
    | leaf => rw [hU] at h; simp at h
    | fork l r =>
      rw [hU] at h
      dsimp only at h
      cases hbs : BTree.bitsRevAcc r (BTree.bitsRevAcc l []) with
      | nil => rw [hbs] at h; simp at h
      | cons b0 r1 =>
        cases r1 with
        | nil => rw [hbs] at h; simp at h
        | cons b1 r2 =>
          cases r2 with
          | nil => rw [hbs] at h; simp at h
          | cons b2 rest =>
            rw [hbs] at h
            dsimp only at h
            have h3 : thirdFromLast (U (2 * j + 2)) = b2 := by
              rw [hU]
              exact thirdFromLast_of_fork_bits hbs
            have hv : (b4ScanRevRefl (b0 :: b1 :: b2 :: rest) []).headD .leaf = V (2 * j + 2) := by
              rw [← hbs]
              change map1 (.fork l r) = V (2 * j + 2)
              rw [← hU]
              rfl
            have hvNext : map1 (map2 ((b4ScanRevRefl (b0 :: b1 :: b2 :: rest) []).headD .leaf)) =
                V (2 * (j + 1) + 1) := by
              rw [hv]
              have hidx : 2 * (j + 1) + 1 = 2 * j + 3 := by omega
              rw [hidx]
              rfl
            rw [hvNext] at h
            rcases ih (j + 1) (if b2 then cnt else cnt + 1) b2 h with ⟨hcnt, hlast, hnext, hue⟩
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [List.range_succ_eq_map, List.map_cons, List.map_map]
              have hhead : thirdFromLast (U (2 * (j + 0 + 1))) = b2 := by
                have hidx : 2 * (j + 0 + 1) = 2 * j + 2 := by omega
                rw [hidx]; exact h3
              have htail : List.map ((fun i => thirdFromLast (U (2 * (j + i + 1)))) ∘ Nat.succ) (List.range k) =
                  (List.range k).map (fun i => thirdFromLast (U (2 * (j + 1 + i + 1)))) := by
                apply List.map_congr_left
                intro i _
                simp only [Function.comp_apply]
                congr 2; omega
              rw [hhead, htail]
              cases b2 <;> simp at hcnt ⊢ <;> omega
            · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
              by_cases hk0 : k = 0
              · subst hk0
                simp only [↓reduceIte] at hlast
                have hidx : 2 * (j + 1) = 2 * j + 2 := by omega
                rw [hidx, h3, hlast]
              · simp only [hk0, ↓reduceIte] at hlast
                have hidx : 2 * (j + (k + 1)) = 2 * (j + 1 + k) := by omega
                rw [hidx, hlast]
            · have hidx : 2 * (j + (k + 1) + 1) = 2 * (j + 1 + k + 1) := by omega
              rw [hidx, hnext]
            · have hidx : 2 * (j + (k + 1) + 2) = 2 * (j + 1 + k + 2) := by omega
              rw [hidx]; exact hue

def b4Step1 (bs : List Bool) (st : List BTree) : List Bool × List BTree :=
  match bs with
  | false :: false :: rest => (rest, .fork .leaf .leaf :: st)
  | true :: false :: rest =>
      match st with
      | right :: st => (rest, .fork right .leaf :: st)
      | _ => (rest, st)
  | false :: true :: rest =>
      match st with
      | left :: st => (rest, .fork .leaf left :: st)
      | _ => (rest, st)
  | true :: true :: rest =>
      match st with
      | left :: right :: st => (rest, .fork right left :: st)
      | _ => (rest, st)
  | _ => (bs, st)

def b4Iter : ℕ → List Bool → List BTree → List Bool × List BTree
  | _, [], st => ([], st)
  | 0, bs, st => b4Step1 bs st
  | k + 1, bs, st =>
      match b4Iter k bs st with
      | (bs', st') => b4Iter k bs' st'

theorem b4Iter_eq (k : ℕ) (bs : List Bool) (st : List BTree) :
    b4ScanRevRefl (b4Iter k bs st).1 (b4Iter k bs st).2 = b4ScanRevRefl bs st := by
  induction k generalizing bs st with
  | zero =>
    cases bs with
    | nil => rfl
    | cons b0 rest =>
      cases rest with
      | nil => cases b0 <;> rfl
      | cons b1 rest' =>
        cases b0 <;> cases b1
        · rfl
        · cases st <;> rfl
        · cases st <;> rfl
        · cases st with
          | nil => rfl
          | cons _ st => cases st <;> rfl
  | succ k ih =>
    cases bs with
    | nil => rfl
    | cons b0 rest =>
      simp only [b4Iter]
      rw [ih (b4Iter k (b0 :: rest) st).1 (b4Iter k (b0 :: rest) st).2, ih]

def b4ScanFast (rev : List Bool) (st : List BTree) : List BTree :=
  match b4Iter 9 rev st with
  | (rev', st') => b4ScanRevRefl rev' st'

theorem b4ScanFast_eq : b4ScanFast = b4ScanRevRefl := by
  funext rev st; exact b4Iter_eq 9 rev st

def map1Fast : BTree → BTree
  | .leaf => .leaf
  | .fork l r => (b4ScanFast (BTree.bitsRevAcc r (BTree.bitsRevAcc l [])) []).headD .leaf

def map2Fast (t : BTree) : BTree :=
  (b4ScanFast (t.bitsRevAcc []).tail [c0]).headD .leaf

theorem map1Fast_eq : map1Fast = map1 := by
  funext t; cases t <;> simp [map1Fast, map1, b4ScanFast_eq]

theorem map2Fast_eq : map2Fast = map2 := by
  funext t; simp [map2Fast, map2, b4ScanFast_eq]

def runCheckBase (v : BTree) (cnt : ℕ) (last : Bool) : Bool :=
  match map2Fast v with
  | .leaf => false
  | .fork l r =>
      match BTree.bitsRevAcc r (BTree.bitsRevAcc l []) with
      | b0 :: b1 :: b2 :: rest =>
          (last == false) && (cnt == 108) && (b2 == true) &&
          isUeBool (map2Fast (map1Fast (map2Fast ((b4ScanFast (b0 :: b1 :: b2 :: rest) []).headD .leaf))))
      | _ => false

theorem runCheckBase_eq : runCheckBase = runCheck 0 := by
  funext v cnt last
  simp [runCheckBase, runCheck, map1Fast_eq, map2Fast_eq, b4ScanFast_eq]

def runCheckStep1 (v : BTree) (cnt : ℕ) : Option (BTree × ℕ × Bool) :=
  match map2Fast v with
  | .leaf => none
  | .fork l r =>
      match BTree.bitsRevAcc r (BTree.bitsRevAcc l []) with
      | b0 :: b1 :: b2 :: rest =>
          let vNext := map1Fast (map2Fast ((b4ScanFast (b0 :: b1 :: b2 :: rest) []).headD .leaf))
          match b2 with
          | true => some (vNext, cnt, true)
          | false => some (vNext, Nat.succ cnt, false)
      | _ => none

def runCheckIter : ℕ → BTree → ℕ → Bool → Option (BTree × ℕ × Bool)
  | 0, v, cnt, _ => runCheckStep1 v cnt
  | d + 1, v, cnt, last =>
      match runCheckIter d v cnt last with
      | none => none
      | some (v', cnt', last') => runCheckIter d v' cnt' last'

def runCheckFinish (o : Option (BTree × ℕ × Bool)) (cont : BTree → ℕ → Bool → Bool) : Bool :=
  match o with
  | none => false
  | some (v, cnt, last) => cont v cnt last

theorem runCheckIter_eq (d k : ℕ) (v : BTree) (cnt : ℕ) (last : Bool) :
    runCheckFinish (runCheckIter d v cnt last) (runCheck k) =
      runCheck (2 ^ d + k) v cnt last := by
  induction d generalizing k v cnt last with
  | zero =>
    simp only [runCheckIter, runCheckFinish, runCheckStep1, runCheck,
               map1Fast_eq, map2Fast_eq, b4ScanFast_eq, pow_zero, Nat.one_add]
    cases map2 v with
    | leaf => rfl
    | fork l r =>
      dsimp only
      cases BTree.bitsRevAcc r (BTree.bitsRevAcc l []) with
      | nil => rfl
      | cons b0 r1 =>
        cases r1 with
        | nil => rfl
        | cons b1 r2 =>
          cases r2 with
          | nil => rfl
          | cons b2 rest => cases b2 <;> rfl
  | succ d ih =>
    simp only [runCheckIter]
    have hstep : ∀ o : Option (BTree × ℕ × Bool),
        runCheckFinish (match o with | none => none | some (v', cnt', last') => runCheckIter d v' cnt' last')
          (runCheck k) =
        runCheckFinish o (runCheck (2 ^ d + k)) := by
      intro o
      cases o with
      | none => rfl
      | some p =>
        rcases p with ⟨v', cnt', last'⟩
        exact ih k v' cnt' last'
    rw [hstep, ih (2 ^ d + k)]
    congr 1; ring

def beqBTree : BTree → BTree → Bool
  | .leaf, .leaf => true
  | .fork a b, .fork c d => beqBTree a c && beqBTree b d
  | _, _ => false

theorem eq_of_beqBTree : ∀ {t₁ t₂ : BTree}, beqBTree t₁ t₂ = true → t₁ = t₂
  | .leaf, .leaf, _ => rfl
  | .fork a b, .fork c d, h => by
    simp only [beqBTree, Bool.and_eq_true] at h
    rw [eq_of_beqBTree h.1, eq_of_beqBTree h.2]

def checkChunk (d : ℕ) (v v' : BTree) (c c' : ℕ) (l l' : Bool) : Bool :=
  match runCheckIter d v c l with
  | none => false
  | some (x, y, z) => beqBTree x v' && (y == c') && (z == l')

theorem runCheck_chunk {d k m : ℕ} {v v' : BTree} {c c' : ℕ} {l l' : Bool}
    (hm : 2 ^ d + k = m)
    (h1 : checkChunk d v v' c c' l l' = true)
    (h2 : runCheck k v' c' l' = true) :
    runCheck m v c l = true := by
  subst hm
  rw [← runCheckIter_eq]
  unfold checkChunk at h1
  unfold runCheckFinish
  cases hiter : runCheckIter d v c l with
  | none => rw [hiter] at h1; simp at h1
  | some p =>
    rw [hiter] at h1
    rcases p with ⟨x, y, z⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    rcases h1 with ⟨⟨hx, rfl⟩, rfl⟩
    rw [eq_of_beqBTree hx]
    exact h2

private abbrev L : BTree := .leaf
private abbrev F : BTree → BTree → BTree := .fork
private abbrev C : BTree := c0

private def chk_32 : BTree :=
  (F L (F (F (F C (F (F C (F (F (F (F L C) L) L) (F L (F L C)))) (F (F L (F L (F C L))) (F (F L (F (F (F C (F C L)) (F L (F (F (F (F (F (F L (F (F (F (F C L) L) C) L)) (F L (F (F C L) L))) L) (F L C)) L) L))) (F (F L (F (F L C) C)) (F L C)))) (F L (F (F (F L (F C L)) C) C)))))) C) L))

private def chk_64 : BTree :=
  (F L (F (F (F C (F (F L C) (F (F (F C (F (F L (F C (F C (F L (F (F L (F L (F L (F C L)))) (F L (F (F (F (F L (F (F L C) L)) (F C C)) (F (F (F L (F (F (F C L) (F C (F L (F L C)))) C)) L) L)) L))))))) (F (F (F (F L (F L (F L C))) (F (F L (F (F C L) C)) L)) C) (F (F (F (F (F (F L (F (F (F L (F C (F (F L (F C (F C (F (F (F (F C L) C) L) L)))) L))) (F L C)) L)) (F L (F L (F (F (F L C) L) C)))) C) (F (F C L) C)) L) L)))) (F L (F (F L (F (F C L) L)) L))) (F (F (F (F (F L (F L (F L (F (F L (F L C)) L)))) L) L) (F L C)) (F (F (F (F L (F (F L C) L)) L) (F L C)) L))))) C) L))

private def chk_96 : BTree :=
  (F L (F (F (F L C) (F (F (F (F (F L (F (F L (F L (F (F C L) (F (F L (F (F L (F (F C (F L (F (F (F (F (F C C) L) L) L) L))) (F L (F (F (F (F L C) C) L) (F L (F (F (F (F C (F C L)) (F C L)) (F L C)) L)))))) (F (F (F L (F (F (F (F L (F (F (F (F (F (F L (F (F (F L (F (F (F (F L (F L (F C L))) (F L (F (F L C) L))) L) L)) L) L)) (F L (F C L))) C) (F (F (F L (F L (F (F (F (F L (F C L)) (F L (F L C))) L) (F (F (F L (F C L)) (F L (F (F L C) C))) L)))) (F C L)) C)) L) (F (F (F L C) C) (F L (F L (F (F L C) (F (F L (F L (F C L))) (F (F L (F C L)) L)))))))) L) (F C (F C L))) C)) (F (F (F C (F (F (F C C) L) (F (F C L) (F L (F C L))))) L) (F L (F (F (F (F L (F L (F L (F L (F (F L (F (F (F (F L (F L (F L (F C C)))) L) L) (F L C))) (F L C)))))) (F C (F L (F (F L C) C)))) C) L)))) L))) L)))) C)) (F (F (F L (F C C)) (F L C)) L)) (F (F (F L (F (F C L) L)) C) L)) L) L)) L))

private def chk_112 : BTree :=
  (F L (F (F (F L C) (F (F (F (F (F (F L (F C L)) (F (F (F (F (F (F (F (F (F (F L (F (F (F L C) L) L)) (F C (F C (F L C)))) L) (F C C)) C) (F (F L (F (F C (F (F L C) L)) (F L (F (F L (F (F (F C (F (F (F L C) (F L (F (F (F (F C C) (F (F L C) C)) (F (F L C) (F L (F L (F L C))))) (F (F C C) C)))) (F C L))) L) (F (F C L) (F L (F (F (F (F C (F (F (F (F C L) (F (F (F L (F L (F (F L (F C (F C C))) C))) (F (F L C) (F L (F L (F (F (F C (F (F (F L (F (F (F (F L (F C L)) L) (F L (F L (F L (F L (F L (F (F C L) L))))))) L)) L) L)) L) L))))) L)) (F (F (F C L) L) (F (F L C) L))) (F L (F L (F (F (F L (F C (F L (F (F (F (F (F (F (F (F (F (F C (F (F L C) L)) C) L) L) L) (F C (F L (F L (F C (F C L)))))) (F (F L (F (F C (F L (F L C))) L)) C)) L) (F (F L (F L (F C L))) L)) (F L (F (F L (F C L)) C)))))) (F (F (F L (F L C)) L) (F (F (F L C) L) L))) L))))) L) L) L))))) L)))) L)) (F (F (F (F C (F (F (F (F L (F L (F C C))) L) L) L)) (F C L)) C) L)) L) C) (F (F (F C C) L) L))) (F L (F C L))) L) L) L)) L))

private def chk_128 : BTree :=
  (F L (F (F L (F L (F L (F (F L (F L C)) (F L (F L (F (F L (F C (F L (F (F L (F (F (F L C) C) (F (F (F (F (F (F L (F L (F L (F (F (F (F (F (F (F C (F (F L (F (F (F C C) L) L)) L)) (F (F (F L (F L (F L C))) L) L)) (F L C)) L) (F L (F (F (F (F (F L (F (F L (F C (F C L))) (F L (F (F C L) (F (F L C) C))))) (F L (F C (F C L)))) L) L) (F (F C (F L (F (F (F L (F L C)) L) L))) L)))) (F L (F C (F (F L C) L)))) L)))) (F L (F L (F (F (F (F L (F (F (F L (F (F L (F (F (F C L) (F C (F L C))) L)) (F (F L C) C))) L) L)) L) (F (F L (F (F (F L (F (F L (F (F (F (F L (F (F (F L (F (F L (F (F (F C L) L) (F L C))) (F (F L (F L (F L (F (F L (F (F (F C C) C) C)) L)))) L))) L) C)) C) (F (F L (F (F (F L C) (F (F C L) L)) (F C L))) (F (F (F C L) (F L (F (F C L) L))) C))) (F C C))) C)) L) L)) (F C (F L (F (F L (F (F (F (F L (F L (F L (F (F C L) C)))) L) (F L (F (F C (F L (F (F (F (F (F L (F C L)) L) (F L (F (F L C) (F C (F (F L C) L))))) L) L))) C))) L)) C))))) L)))) (F (F L (F (F L (F L (F L (F (F (F C L) L) (F (F L (F L C)) L))))) C)) (F L C))) (F C (F L (F (F L (F (F C C) L)) L)))) (F L (F (F L (F (F C (F L (F L C))) C)) C))) C))) (F C C))))) L))))))) L))

private def chk_144 : BTree :=
  (F L (F (F L (F (F L (F L C)) (F (F L (F L (F (F (F (F (F (F (F L (F (F L C) C)) (F (F L (F L C)) L)) L) L) C) (F (F (F (F (F L (F (F C L) L)) (F (F C L) (F C L))) L) (F (F (F (F (F L (F (F (F (F (F C (F (F (F (F (F C L) (F L (F (F (F (F (F L (F (F (F (F (F L (F (F C (F L (F (F L (F (F (F (F (F (F (F C L) L) L) L) C) (F (F (F L (F L C)) L) L)) (F C (F (F (F (F (F L C) (F (F (F C L) L) C)) (F L C)) L) (F C (F (F L C) L)))))) L))) L)) (F L (F (F (F (F L (F L (F C L))) L) (F (F C L) C)) L))) C) L) (F C L))) (F C L)) C) L) L))) L) C) (F L (F C (F (F (F (F L (F (F L (F L (F (F L (F C (F (F L (F L (F L C))) C))) L))) (F C L))) L) (F (F (F (F (F C L) (F L (F C L))) L) L) (F L (F (F C (F C C)) L)))) L))))) (F (F C L) (F (F (F (F L C) L) (F L C)) C))) (F C (F (F C L) C))) (F (F C (F (F C C) L)) (F L (F (F (F (F (F (F (F (F (F L (F L (F L (F (F (F L (F (F (F (F (F C (F C L)) (F C L)) (F L (F L (F (F (F (F L (F L (F C C))) L) L) L)))) L) C)) L) L)))) L) C) (F L (F (F L C) (F L (F L (F L C)))))) L) L) L) L) C)))) L)) L) C) (F (F C (F (F (F L (F (F C L) (F (F C (F L (F C L))) L))) L) (F (F (F C (F L (F L (F (F L (F C L)) L)))) C) L))) L)) L)) L)) L))) (F (F L (F (F C (F (F L (F (F L (F (F C C) L)) (F (F (F L (F (F L (F L (F C L))) C)) L) (F C C)))) (F C C))) L)) L)))) L))

private def chk_160 : BTree :=
  (F L (F (F (F L (F (F L (F L C)) (F (F (F L (F (F C L) C)) (F (F (F (F L (F (F (F L (F (F L (F (F (F (F (F L (F C (F (F L (F L C)) (F (F (F L (F (F (F (F (F C L) (F C C)) (F (F L (F (F (F C (F L (F (F (F C L) L) L))) (F (F (F (F C L) L) L) L)) L)) L)) L) L)) L) (F (F (F C (F L (F L (F L (F L (F (F (F (F C (F (F C (F (F (F (F L (F C (F L (F (F (F (F (F (F (F C L) L) L) L) L) (F L (F C (F (F L (F (F L (F (F (F (F L (F L (F L (F L (F (F L (F L (F C (F L C)))) L))))) L) L) L)) (F (F L (F L (F C (F (F L (F (F L C) (F (F C (F L (F (F L (F (F L C) L)) L))) (F (F L C) L)))) L)))) L))) (F C L))))) (F (F (F (F L (F L C)) (F (F (F C C) (F C L)) C)) L) L))))) (F C L)) (F L C)) L)) (F (F L C) (F (F L C) C)))) L) C) L)))))) (F L (F L (F (F (F (F C (F L (F (F (F (F (F L (F (F C C) L)) L) C) (F C (F L C))) L))) C) C) (F L (F (F (F (F (F L (F L (F C (F (F (F C L) L) (F L (F L (F (F C L) L))))))) (F (F L C) (F L C))) (F (F (F C L) (F L (F L C))) (F L (F (F L (F L (F L (F C (F L (F L (F (F C (F (F C L) L)) L))))))) L)))) L) (F L (F L (F (F C L) L))))))))) (F (F L (F (F L C) (F (F C (F (F L (F (F C L) L)) (F L (F L (F (F L (F (F (F L (F C L)) C) (F L C))) (F L (F C C))))))) (F L (F (F (F L (F C L)) L) L))))) L)))))) (F C (F L (F (F L (F (F (F L C) L) (F L (F C (F (F C C) (F L (F (F C (F C L)) L))))))) L)))) (F L (F (F L (F C (F C L))) L))) (F L C)) L)) L)) L) (F (F (F L (F (F C (F (F L (F C L)) L)) (F (F C L) L))) (F C L)) L))) L) L) L)) L))) C) L))

private theorem chk_step_1 : checkChunk 5 c0 chk_32 0 23 true false = true := by rfl
private theorem chk_step_2 : checkChunk 5 chk_32 chk_64 23 40 false true = true := by rfl
private theorem chk_step_3 : checkChunk 5 chk_64 chk_96 40 64 true false = true := by rfl
private theorem chk_step_4 : checkChunk 4 chk_96 chk_112 64 74 false false = true := by rfl
private theorem chk_step_5 : checkChunk 4 chk_112 chk_128 74 84 false true = true := by rfl
private theorem chk_step_6 : checkChunk 4 chk_128 chk_144 84 93 true true = true := by rfl
private theorem chk_step_7 : checkChunk 4 chk_144 chk_160 93 105 true true = true := by rfl
private theorem chk_step_8 :
    (match runCheckIter 1 chk_160 105 true with
     | none => false
     | some (v1, c1, l1) =>
         match runCheckIter 0 v1 c1 l1 with
         | none => false
         | some (v2, c2, l2) => runCheckBase v2 c2 l2) = true := by rfl

theorem runCheck_163 : runCheck 163 (V 1) 0 true = true := by
  have hv1 : V 1 = c0 := rfl
  rw [hv1]
  have h8 : runCheck 3 chk_160 105 true = true := by
    have h := chk_step_8
    change runCheckFinish (runCheckIter 1 chk_160 105 true)
      (fun v1 c1 l1 => runCheckFinish (runCheckIter 0 v1 c1 l1) runCheckBase) = true at h
    rw [runCheckBase_eq] at h
    have h0 : (fun v1 c1 l1 => runCheckFinish (runCheckIter 0 v1 c1 l1) (runCheck 0)) = runCheck 1 := by
      funext v1 c1 l1; exact runCheckIter_eq 0 0 v1 c1 l1
    rw [h0, runCheckIter_eq 1 1] at h
    rw [show (2 ^ 1 + 1 : ℕ) = 3 from rfl] at h
    exact h
  have h7 : runCheck 19 chk_144 93 true = true := runCheck_chunk rfl chk_step_7 h8
  have h6 : runCheck 35 chk_128 84 true = true := runCheck_chunk rfl chk_step_6 h7
  have h5 : runCheck 51 chk_112 74 false = true := runCheck_chunk rfl chk_step_5 h6
  have h4 : runCheck 67 chk_96 64 false = true := runCheck_chunk rfl chk_step_4 h5
  have h3 : runCheck 99 chk_64 40 true = true := runCheck_chunk rfl chk_step_3 h4
  have h2 : runCheck 131 chk_32 23 false = true := runCheck_chunk rfl chk_step_2 h3
  exact runCheck_chunk rfl chk_step_1 h2

theorem card_filter_range_eq_count (N : ℕ) (f : ℕ → Bool) :
    ((Finset.range N).filter fun i => f i = false).card =
      ((List.range N).map f).count false := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.range_add_one, Finset.filter_insert, List.range_succ, List.map_append,
        List.map_singleton, List.count_append]
    cases hf : f N
    · simp [ih]
    · simp [ih]

theorem final_main :
    entry 163 = false ∧
    ((Finset.range 163).filter fun i => entry (i + 1) = false).card = 108 ∧
    ∀ n : ℕ, 163 < n → entry n = true := by
  have hspec := runCheck_spec 163 0 0 true runCheck_163
  simp only [Nat.zero_add, OfNat.ofNat_ne_zero, ↓reduceIte] at hspec
  rcases hspec with ⟨hcnt, h163, h164, h330⟩
  have h164' : thirdFromLast (U (2 * 164)) = true := by
    rwa [show (163 + 1 : ℕ) = 164 from rfl] at h164
  have h330' : IsUe (U 330) := by
    rwa [show 2 * (163 + 2) = 330 from rfl] at h330
  have hentry163 : entry 163 = false := by
    rw [entry_eq_thirdFromLast 163 (by omega)]
    exact h163
  have hentry164 : entry 164 = true := by
    rw [entry_eq_thirdFromLast 164 (by omega)]
    exact h164'
  refine ⟨hentry163, ?_, ?_⟩
  · have hmap : (List.range 163).map (fun i => thirdFromLast (U (2 * (i + 1)))) =
        (List.range 163).map (fun i => entry (i + 1)) := by
      apply List.map_congr_left
      intro i _
      exact (entry_eq_thirdFromLast (i + 1) (by omega)).symm
    rw [hmap] at hcnt
    rw [card_filter_range_eq_count 163 (fun i => entry (i + 1)), hcnt]
  · intro n hn
    by_cases hn164 : n = 164
    · subst hn164; exact hentry164
    · have hge : 165 ≤ n := by omega
      rw [entry_eq_thirdFromLast n (by omega)]
      have h2n : 2 * n = 330 + 2 * (n - 165) := by omega
      rw [h2n]
      exact thirdFromLast_of_IsUe (U_330_plus_IsUe h330' (n - 165))

end OMA_A179776_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a179776.main :=
  OMA_A179776_Proof.final_main
