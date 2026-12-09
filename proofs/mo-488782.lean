import OMAStatements.S_mo_488782

namespace OMA.P_mo_488782

open OMA.S_mo_488782

/-! ### Part 1: Concrete counterexample to Gonshor's literal 4-sum inequality -/

private lemma part1 :
    ∃ (x y z w xL yL : SignSeq),
      IsLeftOpt xL x ∧ IsLeftOpt yL y ∧
      xL.length < x.length ∧ yL.length < y.length ∧
      ¬ (xL.length + y.length + x.length + yL.length <
          x.length + y.length + z.length + w.length) := by
  refine ⟨[true, true], [true, true], [], [], [true], [true], ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨[true], rfl⟩, trivial⟩
  · exact ⟨⟨[true], rfl⟩, trivial⟩
  · exact Nat.lt_succ_self 1
  · exact Nat.lt_succ_self 1
  · decide

/-! ### Part 2: Corrected well-founded mutual induction over any `BirthdayMonoid` -/

private lemma part2 :
    ∀ (M : BirthdayMonoid) (α : Type) (b : α → M.O)
      (A : α → α → Prop) (B : α → α → α → α → Prop),
      (∀ x y,
        (∀ u v, M.lt (pairMeasure M b u v) (pairMeasure M b x y) → A u v) →
        (∀ u v s t, M.lt (quadMax M b u v s t) (pairMeasure M b x y) → B u v s t) →
        A x y) →
      (∀ x y z w,
        (∀ u v, bmLe M (pairMeasure M b u v) (quadMax M b x y z w) → A u v) →
        (∀ u v s t, quadLt M b u v s t x y z w → B u v s t) →
        B x y z w) →
      (∀ x y, A x y) ∧ (∀ x y z w, B x y z w) := by
  intro M α b A B stepA stepB
  have hMain : ∀ N : M.O,
      (∀ x y, pairMeasure M b x y = N → A x y) ∧
      (∀ x y z w, quadMax M b x y z w = N → B x y z w) := by
    intro N
    refine M.wf.induction (C := fun N =>
      (∀ x y, pairMeasure M b x y = N → A x y) ∧
      (∀ x y z w, quadMax M b x y z w = N → B x y z w)) N ?_
    intro N ih
    have hA : ∀ x y, pairMeasure M b x y = N → A x y := by
      intro x y hxy
      apply stepA x y
      · intro u v hlt
        rw [hxy] at hlt
        exact (ih (pairMeasure M b u v) hlt).1 u v rfl
      · intro u v s t hlt
        rw [hxy] at hlt
        exact (ih (quadMax M b u v s t) hlt).2 u v s t rfl
    have hB : ∀ S : M.O, ∀ x y z w,
        quadMax M b x y z w = N → quadSum M b x y z w = S → B x y z w := by
      intro S
      refine M.wf.induction (C := fun S => ∀ x y z w,
        quadMax M b x y z w = N → quadSum M b x y z w = S → B x y z w) S ?_
      intro S ihS x y z w hmax hsum
      apply stepB x y z w
      · intro u v hle
        cases hle with
        | inl heq => exact hA u v (heq.trans hmax)
        | inr hlt =>
          rw [hmax] at hlt
          exact (ih (pairMeasure M b u v) hlt).1 u v rfl
      · intro u v s t hlt
        cases hlt with
        | inl hltM =>
          rw [hmax] at hltM
          exact (ih (quadMax M b u v s t) hltM).2 u v s t rfl
        | inr hEqLt =>
          rcases hEqLt with ⟨heqM, hltS⟩
          rw [hsum] at hltS
          exact ihS (quadSum M b u v s t) hltS u v s t (heqM.trans hmax) rfl
    exact ⟨hA, fun x y z w hmax => hB (quadSum M b x y z w) x y z w hmax rfl⟩
  exact ⟨fun x y => (hMain (pairMeasure M b x y)).1 x y rfl,
         fun x y z w => (hMain (quadMax M b x y z w)).2 x y z w rfl⟩

/-! ### Part 3: Strict decrease of `quadMax` for all four closure subcalls -/

private lemma nadd_lt_right (M : BirthdayMonoid) (a : M.O) {b c : M.O} (h : M.lt b c) :
    M.lt (M.nadd a b) (M.nadd a c) := by
  rw [M.nadd_comm a b, M.nadd_comm a c]
  exact M.nadd_lt_left a h

private lemma nadd_le_lt (M : BirthdayMonoid) {a b c d : M.O}
    (hab : bmLe M a b) (hcd : M.lt c d) : M.lt (M.nadd a c) (M.nadd b d) := by
  cases hab with
  | inl heq => rw [heq]; exact nadd_lt_right M b hcd
  | inr hlt => exact M.lt_trans (M.nadd_lt_left c hlt) (nadd_lt_right M b hcd)

private lemma nadd_lt_le (M : BirthdayMonoid) {a b c d : M.O}
    (hab : M.lt a b) (hcd : bmLe M c d) : M.lt (M.nadd a c) (M.nadd b d) := by
  cases hcd with
  | inl heq => rw [heq]; exact M.nadd_lt_left d hab
  | inr hlt => exact M.lt_trans (M.nadd_lt_left c hab) (nadd_lt_right M b hlt)

private lemma part3 :
    ∀ (M : BirthdayMonoid) (α : Type) (b : α → M.O)
      (x y xL xR yL yR : α),
      M.lt (b xL) (b x) → M.lt (b xR) (b x) →
      M.lt (b yL) (b y) → M.lt (b yR) (b y) →
      M.lt (quadMax M b xL x yL yR) (pairMeasure M b x y) ∧
      M.lt (quadMax M b xL xR yL y) (pairMeasure M b x y) ∧
      M.lt (quadMax M b xL xR y yR) (pairMeasure M b x y) ∧
      M.lt (quadMax M b x xR yL yR) (pairMeasure M b x y) := by
  intro M α b x y xL xR yL yR hxL hxR hyL hyR
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact nadd_le_lt M (M.max_le (Or.inr hxL) (Or.inl rfl)) (M.max_lt hyL hyR)
  · exact nadd_lt_le M (M.max_lt hxL hxR) (M.max_le (Or.inr hyL) (Or.inl rfl))
  · exact nadd_lt_le M (M.max_lt hxL hxR) (M.max_le (Or.inl rfl) (Or.inr hyR))
  · exact nadd_le_lt M (M.max_le (Or.inl rfl) (Or.inr hxR)) (M.max_lt hyL hyR)

/-! ### Part 4: Concrete realization on `SignSeq` and `Dyadic` (zero `omega`) -/

private lemma intPow2_pos : ∀ n : Nat, (0 : Int) < intPow2 n
  | 0 => Int.zero_lt_one
  | n + 1 => by
    have h := intPow2_pos n
    change (0 : Int) < 2 * intPow2 n
    exact Int.mul_pos (by decide) h

private lemma intPow2_add (m n : Nat) : intPow2 (m + n) = intPow2 m * intPow2 n := by
  induction m with
  | zero =>
    rw [Nat.zero_add]
    change intPow2 n = 1 * intPow2 n
    rw [Int.one_mul]
  | succ k ih =>
    rw [Nat.succ_add]
    change 2 * intPow2 (k + n) = (2 * intPow2 k) * intPow2 n
    rw [ih, Int.mul_assoc]

private lemma int_add_lt_add {a b c d : Int} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  Int.lt_trans (Int.add_lt_add_right h1 c) (Int.add_lt_add_left h2 b)

private lemma int_neg_lt_neg {a b : Int} (h : a < b) : -b < -a := by
  have h1 := Int.add_lt_add_left h (-a + -b)
  rw [Int.add_comm (-a) (-b), Int.add_assoc (-b) (-a) a, Int.add_left_neg, Int.add_zero] at h1
  rw [Int.add_comm (-b) (-a), Int.add_assoc (-a) (-b) b, Int.add_left_neg, Int.add_zero] at h1
  exact h1

private lemma int_sub_pos_of_lt {a b : Int} (h : a < b) : (0 : Int) < b + -a := by
  have h1 := Int.add_lt_add_right h (-a)
  rw [Int.add_right_neg] at h1
  exact h1

private lemma int_lt_of_sub_pos {a b : Int} (h : (0 : Int) < b + -a) : a < b := by
  have h1 := Int.add_lt_add_right h a
  rw [Int.zero_add, Int.add_assoc, Int.add_left_neg, Int.add_zero] at h1
  exact h1

private lemma int_mul_lt_mul_right {a b c : Int} (h : a < b) (hc : (0 : Int) < c) :
    a * c < b * c := by
  apply int_lt_of_sub_pos
  have h1 : b * c + -(a * c) = (b + -a) * c := by
    rw [Int.add_mul, Int.neg_mul]
  rw [h1]
  exact Int.mul_pos (int_sub_pos_of_lt h) hc

private lemma int_lt_of_mul_lt_mul_right {a b c : Int} (h : a * c < b * c) (hc : (0 : Int) < c) :
    a < b := by
  apply int_lt_of_sub_pos
  have hpos : (0 : Int) < (b + -a) * c := by
    rw [Int.add_mul, Int.neg_mul]
    exact int_sub_pos_of_lt h
  cases Int.lt_trichotomy 0 (b + -a) with
  | inl hlt => exact hlt
  | inr hge =>
    cases hge with
    | inl heq =>
      rw [← heq, Int.zero_mul] at hpos
      exact absurd hpos (Int.lt_irrefl 0)
    | inr hgt =>
      have hneg : (b + -a) * c < 0 := by
        have h2 := Int.mul_pos (int_sub_pos_of_lt hgt) hc
        rw [Int.zero_add, Int.neg_mul] at h2
        have h3 := int_neg_lt_neg h2
        rw [Int.neg_neg, Int.neg_zero] at h3
        exact h3
      exact absurd (Int.lt_trans hpos hneg) (Int.lt_irrefl 0)

private lemma evalTail_bounds : ∀ s : SignSeq,
    -intPow2 (evalTail s).2 < (evalTail s).1 ∧ (evalTail s).1 < intPow2 (evalTail s).2
  | [] => ⟨by decide, by decide⟩
  | true :: r => by
    have ⟨hl, hu⟩ := evalTail_bounds r
    let p := evalTail r
    change -(2 * intPow2 p.2) < intPow2 p.2 + p.1 ∧ intPow2 p.2 + p.1 < 2 * intPow2 p.2
    have h2 : 2 * intPow2 p.2 = intPow2 p.2 + intPow2 p.2 := by
      rw [Int.two_mul]
    constructor
    · rw [h2, Int.neg_add]
      have hpos : -intPow2 p.2 < intPow2 p.2 :=
        Int.lt_trans (by
          have hp := int_neg_lt_neg (intPow2_pos p.2)
          rw [Int.neg_zero] at hp
          exact hp) (intPow2_pos p.2)
      exact int_add_lt_add hpos hl
    · rw [h2]
      exact Int.add_lt_add_left hu (intPow2 p.2)
  | false :: r => by
    have ⟨hl, hu⟩ := evalTail_bounds r
    let p := evalTail r
    change -(2 * intPow2 p.2) < -intPow2 p.2 + p.1 ∧ -intPow2 p.2 + p.1 < 2 * intPow2 p.2
    have h2 : 2 * intPow2 p.2 = intPow2 p.2 + intPow2 p.2 := Int.two_mul (intPow2 p.2)
    constructor
    · rw [h2, Int.neg_add]
      exact Int.add_lt_add_left hl (-intPow2 p.2)
    · rw [h2]
      have hpos : -intPow2 p.2 < intPow2 p.2 :=
        Int.lt_trans (by
          have hp := int_neg_lt_neg (intPow2_pos p.2)
          rw [Int.neg_zero] at hp
          exact hp) (intPow2_pos p.2)
      exact int_add_lt_add hpos hu

private lemma evalTail_true_pos (r : SignSeq) : (0 : Int) < (evalTail (true :: r)).1 := by
  have ⟨hl, _⟩ := evalTail_bounds r
  change (0 : Int) < intPow2 (evalTail r).2 + (evalTail r).1
  have h := Int.add_lt_add_left hl (intPow2 (evalTail r).2)
  rw [Int.add_right_neg] at h
  exact h

private lemma evalTail_false_neg (r : SignSeq) : (evalTail (false :: r)).1 < (0 : Int) := by
  have ⟨_, hu⟩ := evalTail_bounds r
  change -intPow2 (evalTail r).2 + (evalTail r).1 < 0
  have h := Int.add_lt_add_left hu (-intPow2 (evalTail r).2)
  rw [Int.add_left_neg] at h
  exact h

private lemma evalPos_pos : ∀ s : SignSeq, (0 : Int) < (evalPos s).1
  | [] => Int.zero_lt_one
  | true :: r => by
    have h := evalPos_pos r
    change (0 : Int) < (evalPos r).1 + intPow2 (evalPos r).2
    have h2 := int_add_lt_add h (intPow2_pos (evalPos r).2)
    rw [Int.zero_add] at h2
    exact h2
  | false :: r => evalTail_true_pos r

private lemma evalPos_false_lt_one (r : SignSeq) :
    (evalPos (false :: r)).1 < intPow2 (evalPos (false :: r)).2 :=
  (evalTail_bounds (true :: r)).2

private lemma evalPos_true_gt_one (r : SignSeq) :
    intPow2 (evalPos (true :: r)).2 < (evalPos (true :: r)).1 := by
  have h := evalPos_pos r
  change intPow2 (evalPos r).2 < (evalPos r).1 + intPow2 (evalPos r).2
  have h1 := Int.add_lt_add_right h (intPow2 (evalPos r).2)
  rw [Int.zero_add] at h1
  exact h1

private lemma evalNeg_neg : ∀ s : SignSeq, (evalNeg s).1 < (0 : Int)
  | [] => by decide
  | false :: r => by
    have h := evalNeg_neg r
    change (evalNeg r).1 - intPow2 (evalNeg r).2 < 0
    have hp : -intPow2 (evalNeg r).2 < 0 := by
      have hp' := int_neg_lt_neg (intPow2_pos (evalNeg r).2)
      rw [Int.neg_zero] at hp'
      exact hp'
    have h2 := int_add_lt_add h hp
    rw [Int.zero_add] at h2
    exact h2
  | true :: r => evalTail_false_neg r

private lemma evalNeg_true_gt_neg_one (r : SignSeq) :
    -intPow2 (evalNeg (true :: r)).2 < (evalNeg (true :: r)).1 :=
  (evalTail_bounds (false :: r)).1

private lemma evalNeg_false_lt_neg_one (r : SignSeq) :
    (evalNeg (false :: r)).1 < -intPow2 (evalNeg (false :: r)).2 := by
  have h := evalNeg_neg r
  change (evalNeg r).1 - intPow2 (evalNeg r).2 < -intPow2 (evalNeg r).2
  have h1 := Int.add_lt_add_right h (-intPow2 (evalNeg r).2)
  rw [Int.zero_add] at h1
  exact h1

private lemma dyadicLt_shift_half (c : Int) (a b : S_mo_488782.Dyadic) :
    dyadicLt (c * intPow2 a.2 + a.1, a.2 + 1) (c * intPow2 b.2 + b.1, b.2 + 1) ↔
      dyadicLt a b := by
  unfold dyadicLt
  change (c * intPow2 a.2 + a.1) * (2 * intPow2 b.2) <
      (c * intPow2 b.2 + b.1) * (2 * intPow2 a.2) ↔
    a.1 * intPow2 b.2 < b.1 * intPow2 a.2
  have hl : (c * intPow2 a.2 + a.1) * (2 * intPow2 b.2) =
      2 * (c * intPow2 a.2 * intPow2 b.2) + (a.1 * intPow2 b.2) * 2 := by
    rw [Int.add_mul]
    have h1 : c * intPow2 a.2 * (2 * intPow2 b.2) = 2 * (c * intPow2 a.2 * intPow2 b.2) := by
      rw [Int.mul_comm (2 : Int) (intPow2 b.2), ← Int.mul_assoc, Int.mul_comm _ (2 : Int)]
    have h2 : a.1 * (2 * intPow2 b.2) = a.1 * intPow2 b.2 * 2 := by
      rw [Int.mul_comm (2 : Int) (intPow2 b.2), ← Int.mul_assoc]
    rw [h1, h2]
  have hr : (c * intPow2 b.2 + b.1) * (2 * intPow2 a.2) =
      2 * (c * intPow2 a.2 * intPow2 b.2) + (b.1 * intPow2 a.2) * 2 := by
    rw [Int.add_mul]
    have h1 : c * intPow2 b.2 * (2 * intPow2 a.2) = 2 * (c * intPow2 a.2 * intPow2 b.2) := by ac_rfl
    have h2 : b.1 * (2 * intPow2 a.2) = b.1 * intPow2 a.2 * 2 := by
      rw [Int.mul_comm (2 : Int) (intPow2 a.2), ← Int.mul_assoc]
    rw [h1, h2]
  rw [hl, hr]
  constructor
  · intro h
    have h1 := Int.add_lt_add_left h (-(2 * (c * intPow2 a.2 * intPow2 b.2)))
    rw [← Int.add_assoc, Int.add_left_neg, Int.zero_add,
      ← Int.add_assoc, Int.add_left_neg, Int.zero_add] at h1
    exact int_lt_of_mul_lt_mul_right h1 (by decide)
  · intro h
    exact Int.add_lt_add_left (int_mul_lt_mul_right h (by decide)) _

private lemma dyadicLt_shift_one (c : Int) (a b : S_mo_488782.Dyadic) :
    dyadicLt (a.1 + c * intPow2 a.2, a.2) (b.1 + c * intPow2 b.2, b.2) ↔ dyadicLt a b := by
  unfold dyadicLt
  dsimp only
  have hl : (a.1 + c * intPow2 a.2) * intPow2 b.2 =
      a.1 * intPow2 b.2 + c * intPow2 a.2 * intPow2 b.2 := by
    rw [Int.add_mul]
  have hr : (b.1 + c * intPow2 b.2) * intPow2 a.2 =
      b.1 * intPow2 a.2 + c * intPow2 a.2 * intPow2 b.2 := by
    rw [Int.add_mul, Int.mul_assoc c (intPow2 b.2) (intPow2 a.2),
      Int.mul_comm (intPow2 b.2) (intPow2 a.2), ← Int.mul_assoc]
  rw [hl, hr]
  constructor
  · intro h
    have h1 := Int.add_lt_add_right h (-(c * intPow2 a.2 * intPow2 b.2))
    rw [Int.add_assoc, Int.add_right_neg, Int.add_zero,
      Int.add_assoc, Int.add_right_neg, Int.add_zero] at h1
    exact h1
  · intro h
    exact Int.add_lt_add_right h _

private lemma evalTail_lt_iff : ∀ s t : SignSeq, signLt s t ↔ dyadicLt (evalTail s) (evalTail t)
  | [], [] => ⟨False.elim, fun h => absurd h (Int.lt_irrefl 0)⟩
  | [], true :: r => ⟨fun _ => by
      unfold dyadicLt
      change 0 * intPow2 _ < (evalTail (true :: r)).1 * 1
      rw [Int.zero_mul, Int.mul_one]
      exact evalTail_true_pos r,
    fun _ => trivial⟩
  | [], false :: r => ⟨False.elim, fun h => by
      unfold dyadicLt at h
      change 0 * intPow2 _ < (evalTail (false :: r)).1 * 1 at h
      rw [Int.zero_mul, Int.mul_one] at h
      exact absurd (Int.lt_trans h (evalTail_false_neg r)) (Int.lt_irrefl 0)⟩
  | false :: r, [] => ⟨fun _ => by
      unfold dyadicLt
      change (evalTail (false :: r)).1 * 1 < 0 * intPow2 _
      rw [Int.mul_one, Int.zero_mul]
      exact evalTail_false_neg r,
    fun _ => trivial⟩
  | true :: r, [] => ⟨False.elim, fun h => by
      unfold dyadicLt at h
      change (evalTail (true :: r)).1 * 1 < 0 * intPow2 _ at h
      rw [Int.mul_one, Int.zero_mul] at h
      exact absurd (Int.lt_trans (evalTail_true_pos r) h) (Int.lt_irrefl 0)⟩
  | false :: r1, true :: r2 => ⟨fun _ => by
      unfold dyadicLt
      have h1 : (evalTail (false :: r1)).1 * intPow2 (evalTail (true :: r2)).2 < 0 := by
        have hp := Int.mul_pos (int_sub_pos_of_lt (evalTail_false_neg r1))
          (intPow2_pos (evalTail (true :: r2)).2)
        rw [Int.zero_add, Int.neg_mul] at hp
        have h' := int_neg_lt_neg hp
        rw [Int.neg_neg, Int.neg_zero] at h'
        exact h'
      have h2 : 0 < (evalTail (true :: r2)).1 * intPow2 (evalTail (false :: r1)).2 :=
        Int.mul_pos (evalTail_true_pos r2) (intPow2_pos (evalTail (false :: r1)).2)
      exact Int.lt_trans h1 h2,
    fun _ => trivial⟩
  | true :: r1, false :: r2 => ⟨False.elim, fun h => by
      unfold dyadicLt at h
      have h1 : 0 < (evalTail (true :: r1)).1 * intPow2 (evalTail (false :: r2)).2 :=
        Int.mul_pos (evalTail_true_pos r1) (intPow2_pos (evalTail (false :: r2)).2)
      have h2 : (evalTail (false :: r2)).1 * intPow2 (evalTail (true :: r1)).2 < 0 := by
        have hp := Int.mul_pos (int_sub_pos_of_lt (evalTail_false_neg r2))
          (intPow2_pos (evalTail (true :: r1)).2)
        rw [Int.zero_add, Int.neg_mul] at hp
        have h' := int_neg_lt_neg hp
        rw [Int.neg_neg, Int.neg_zero] at h'
        exact h'
      exact absurd (Int.lt_trans (Int.lt_trans h1 h) h2) (Int.lt_irrefl 0)⟩
  | true :: r1, true :: r2 => by
    change signLt r1 r2 ↔
      dyadicLt (intPow2 (evalTail r1).2 + (evalTail r1).1, (evalTail r1).2 + 1)
               (intPow2 (evalTail r2).2 + (evalTail r2).1, (evalTail r2).2 + 1)
    have hsh := dyadicLt_shift_half 1 (evalTail r1) (evalTail r2)
    rw [Int.one_mul, Int.one_mul] at hsh
    exact (evalTail_lt_iff r1 r2).trans hsh.symm
  | false :: r1, false :: r2 => by
    change signLt r1 r2 ↔
      dyadicLt (-intPow2 (evalTail r1).2 + (evalTail r1).1, (evalTail r1).2 + 1)
               (-intPow2 (evalTail r2).2 + (evalTail r2).1, (evalTail r2).2 + 1)
    have hsh := dyadicLt_shift_half (-1) (evalTail r1) (evalTail r2)
    rw [Int.neg_mul, Int.one_mul, Int.neg_mul, Int.one_mul] at hsh
    exact (evalTail_lt_iff r1 r2).trans hsh.symm

private lemma evalPos_lt_iff : ∀ s t : SignSeq, signLt s t ↔ dyadicLt (evalPos s) (evalPos t)
  | [], [] => ⟨False.elim, fun h => absurd h (Int.lt_irrefl 1)⟩
  | [], true :: r => ⟨fun _ => by
      unfold dyadicLt
      change 1 * intPow2 (evalPos (true :: r)).2 < (evalPos (true :: r)).1 * 1
      rw [Int.one_mul, Int.mul_one]
      exact evalPos_true_gt_one r,
    fun _ => trivial⟩
  | [], false :: r => ⟨False.elim, fun h => by
      unfold dyadicLt at h
      change 1 * intPow2 (evalPos (false :: r)).2 < (evalPos (false :: r)).1 * 1 at h
      rw [Int.one_mul, Int.mul_one] at h
      exact absurd (Int.lt_trans h (evalPos_false_lt_one r)) (Int.lt_irrefl _)⟩
  | false :: r, [] => ⟨fun _ => by
      unfold dyadicLt
      change (evalPos (false :: r)).1 * 1 < 1 * intPow2 (evalPos (false :: r)).2
      rw [Int.mul_one, Int.one_mul]
      exact evalPos_false_lt_one r,
    fun _ => trivial⟩
  | true :: r, [] => ⟨False.elim, fun h => by
      unfold dyadicLt at h
      change (evalPos (true :: r)).1 * 1 < 1 * intPow2 (evalPos (true :: r)).2 at h
      rw [Int.mul_one, Int.one_mul] at h
      exact absurd (Int.lt_trans (evalPos_true_gt_one r) h) (Int.lt_irrefl _)⟩
  | false :: r1, true :: r2 => ⟨fun _ => by
      unfold dyadicLt
      have h1 := int_mul_lt_mul_right (evalPos_false_lt_one r1)
        (intPow2_pos (evalPos (true :: r2)).2)
      have h2 := int_mul_lt_mul_right (evalPos_true_gt_one r2)
        (intPow2_pos (evalPos (false :: r1)).2)
      rw [Int.mul_comm (intPow2 (evalPos (true :: r2)).2) (intPow2 (evalPos (false :: r1)).2)] at h2
      exact Int.lt_trans h1 h2,
    fun _ => trivial⟩
  | true :: r1, false :: r2 => ⟨False.elim, fun h => by
      unfold dyadicLt at h
      have h1 := int_mul_lt_mul_right (evalPos_true_gt_one r1)
        (intPow2_pos (evalPos (false :: r2)).2)
      have h2 := int_mul_lt_mul_right (evalPos_false_lt_one r2)
        (intPow2_pos (evalPos (true :: r1)).2)
      rw [Int.mul_comm (intPow2 (evalPos (false :: r2)).2) (intPow2 (evalPos (true :: r1)).2)] at h2
      exact absurd (Int.lt_trans (Int.lt_trans h1 h) h2) (Int.lt_irrefl _)⟩
  | true :: r1, true :: r2 => by
    change signLt r1 r2 ↔
      dyadicLt ((evalPos r1).1 + intPow2 (evalPos r1).2, (evalPos r1).2)
               ((evalPos r2).1 + intPow2 (evalPos r2).2, (evalPos r2).2)
    have hsh := dyadicLt_shift_one 1 (evalPos r1) (evalPos r2)
    rw [Int.one_mul, Int.one_mul] at hsh
    exact (evalPos_lt_iff r1 r2).trans hsh.symm
  | false :: r1, false :: r2 => by
    change signLt r1 r2 ↔
      dyadicLt (intPow2 (evalTail r1).2 + (evalTail r1).1, (evalTail r1).2 + 1)
               (intPow2 (evalTail r2).2 + (evalTail r2).1, (evalTail r2).2 + 1)
    have hsh := dyadicLt_shift_half 1 (evalTail r1) (evalTail r2)
    rw [Int.one_mul, Int.one_mul] at hsh
    exact (evalTail_lt_iff r1 r2).trans hsh.symm

private lemma evalNeg_lt_iff : ∀ s t : SignSeq, signLt s t ↔ dyadicLt (evalNeg s) (evalNeg t)
  | [], [] => ⟨False.elim, fun h => absurd h (Int.lt_irrefl ((-1 : Int) * 1))⟩
  | [], true :: r => ⟨fun _ => by
      unfold dyadicLt
      change (-1) * intPow2 (evalNeg (true :: r)).2 < (evalNeg (true :: r)).1 * 1
      rw [Int.neg_mul, Int.one_mul, Int.mul_one]
      exact evalNeg_true_gt_neg_one r,
    fun _ => trivial⟩
  | [], false :: r => ⟨False.elim, fun h => by
      unfold dyadicLt at h
      change (-1) * intPow2 (evalNeg (false :: r)).2 < (evalNeg (false :: r)).1 * 1 at h
      rw [Int.neg_mul, Int.one_mul, Int.mul_one] at h
      exact absurd (Int.lt_trans h (evalNeg_false_lt_neg_one r)) (Int.lt_irrefl _)⟩
  | false :: r, [] => ⟨fun _ => by
      unfold dyadicLt
      change (evalNeg (false :: r)).1 * 1 < (-1) * intPow2 (evalNeg (false :: r)).2
      rw [Int.mul_one, Int.neg_mul, Int.one_mul]
      exact evalNeg_false_lt_neg_one r,
    fun _ => trivial⟩
  | true :: r, [] => ⟨False.elim, fun h => by
      unfold dyadicLt at h
      change (evalNeg (true :: r)).1 * 1 < (-1) * intPow2 (evalNeg (true :: r)).2 at h
      rw [Int.mul_one, Int.neg_mul, Int.one_mul] at h
      exact absurd (Int.lt_trans (evalNeg_true_gt_neg_one r) h) (Int.lt_irrefl _)⟩
  | false :: r1, true :: r2 => ⟨fun _ => by
      unfold dyadicLt
      have h1 := int_mul_lt_mul_right (evalNeg_false_lt_neg_one r1)
        (intPow2_pos (evalNeg (true :: r2)).2)
      have h2 := int_mul_lt_mul_right (evalNeg_true_gt_neg_one r2)
        (intPow2_pos (evalNeg (false :: r1)).2)
      rw [Int.neg_mul,
        Int.mul_comm (intPow2 (evalNeg (true :: r2)).2) (intPow2 (evalNeg (false :: r1)).2)] at h2
      rw [Int.neg_mul] at h1
      exact Int.lt_trans h1 h2,
    fun _ => trivial⟩
  | true :: r1, false :: r2 => ⟨False.elim, fun h => by
      unfold dyadicLt at h
      have h1 := int_mul_lt_mul_right (evalNeg_true_gt_neg_one r1)
        (intPow2_pos (evalNeg (false :: r2)).2)
      have h2 := int_mul_lt_mul_right (evalNeg_false_lt_neg_one r2)
        (intPow2_pos (evalNeg (true :: r1)).2)
      rw [Int.neg_mul] at h1
      rw [Int.neg_mul,
        Int.mul_comm (intPow2 (evalNeg (false :: r2)).2) (intPow2 (evalNeg (true :: r1)).2)] at h2
      exact absurd (Int.lt_trans (Int.lt_trans h1 h) h2) (Int.lt_irrefl _)⟩
  | false :: r1, false :: r2 => by
    change signLt r1 r2 ↔
      dyadicLt ((evalNeg r1).1 - intPow2 (evalNeg r1).2, (evalNeg r1).2)
               ((evalNeg r2).1 - intPow2 (evalNeg r2).2, (evalNeg r2).2)
    have hsh := dyadicLt_shift_one (-1) (evalNeg r1) (evalNeg r2)
    rw [Int.neg_mul, Int.one_mul, Int.neg_mul, Int.one_mul] at hsh
    exact (evalNeg_lt_iff r1 r2).trans hsh.symm
  | true :: r1, true :: r2 => by
    change signLt r1 r2 ↔
      dyadicLt (-intPow2 (evalTail r1).2 + (evalTail r1).1, (evalTail r1).2 + 1)
               (-intPow2 (evalTail r2).2 + (evalTail r2).1, (evalTail r2).2 + 1)
    have hsh := dyadicLt_shift_half (-1) (evalTail r1) (evalTail r2)
    rw [Int.neg_mul, Int.one_mul, Int.neg_mul, Int.one_mul] at hsh
    exact (evalTail_lt_iff r1 r2).trans hsh.symm

private lemma signLt_iff_dyadicLt :
    ∀ s t : SignSeq, signLt s t ↔ dyadicLt (evalSignSeq s) (evalSignSeq t)
  | [], [] => ⟨False.elim, fun h => absurd h (Int.lt_irrefl 0)⟩
  | [], true :: r => ⟨fun _ => by
      unfold dyadicLt
      change 0 * intPow2 _ < (evalPos r).1 * 1
      rw [Int.zero_mul, Int.mul_one]
      exact evalPos_pos r,
    fun _ => trivial⟩
  | [], false :: r => ⟨False.elim, fun h => by
      unfold dyadicLt at h
      change 0 * intPow2 _ < (evalNeg r).1 * 1 at h
      rw [Int.zero_mul, Int.mul_one] at h
      exact absurd (Int.lt_trans h (evalNeg_neg r)) (Int.lt_irrefl 0)⟩
  | false :: r, [] => ⟨fun _ => by
      unfold dyadicLt
      change (evalNeg r).1 * 1 < 0 * intPow2 _
      rw [Int.mul_one, Int.zero_mul]
      exact evalNeg_neg r,
    fun _ => trivial⟩
  | true :: r, [] => ⟨False.elim, fun h => by
      unfold dyadicLt at h
      change (evalPos r).1 * 1 < 0 * intPow2 _ at h
      rw [Int.mul_one, Int.zero_mul] at h
      exact absurd (Int.lt_trans (evalPos_pos r) h) (Int.lt_irrefl 0)⟩
  | false :: r1, true :: r2 => ⟨fun _ => by
      unfold dyadicLt
      have h1 : (evalNeg r1).1 * intPow2 (evalPos r2).2 < 0 := by
        have hp := Int.mul_pos (int_sub_pos_of_lt (evalNeg_neg r1)) (intPow2_pos (evalPos r2).2)
        rw [Int.zero_add, Int.neg_mul] at hp
        have h' := int_neg_lt_neg hp
        rw [Int.neg_neg, Int.neg_zero] at h'
        exact h'
      have h2 : 0 < (evalPos r2).1 * intPow2 (evalNeg r1).2 :=
        Int.mul_pos (evalPos_pos r2) (intPow2_pos (evalNeg r1).2)
      exact Int.lt_trans h1 h2,
    fun _ => trivial⟩
  | true :: r1, false :: r2 => ⟨False.elim, fun h => by
      unfold dyadicLt at h
      have h1 : 0 < (evalPos r1).1 * intPow2 (evalNeg r2).2 :=
        Int.mul_pos (evalPos_pos r1) (intPow2_pos (evalNeg r2).2)
      have h2 : (evalNeg r2).1 * intPow2 (evalPos r1).2 < 0 := by
        have hp := Int.mul_pos (int_sub_pos_of_lt (evalNeg_neg r2)) (intPow2_pos (evalPos r1).2)
        rw [Int.zero_add, Int.neg_mul] at hp
        have h' := int_neg_lt_neg hp
        rw [Int.neg_neg, Int.neg_zero] at h'
        exact h'
      exact absurd (Int.lt_trans (Int.lt_trans h1 h) h2) (Int.lt_irrefl 0)⟩
  | true :: r1, true :: r2 => evalPos_lt_iff r1 r2
  | false :: r1, false :: r2 => evalNeg_lt_iff r1 r2

private lemma signLt_irrefl : ∀ s : SignSeq, ¬ signLt s s
  | [] => False.elim
  | true :: r => signLt_irrefl r
  | false :: r => signLt_irrefl r

private lemma opt_length_lt (p s : SignSeq) (h : IsLeftOpt p s ∨ IsRightOpt p s) :
    p.length < s.length := by
  have ⟨⟨r, hr⟩, hne⟩ : IsPrefix p s ∧ p ≠ s := by
    cases h with
    | inl hl => exact ⟨hl.1, fun heq => by rw [heq] at hl; exact signLt_irrefl s hl.2⟩
    | inr hr => exact ⟨hr.1, fun heq => by rw [heq] at hr; exact signLt_irrefl s hr.2⟩
  cases r with
  | nil =>
    rw [List.append_nil] at hr
    exact absurd hr hne
  | cons b r' =>
    rw [← hr, List.length_append]
    change p.length < p.length + (r'.length + 1)
    exact Nat.lt_add_of_pos_right (Nat.succ_pos r'.length)

/-! ### Dyadic algebraic identities for multiplication monotonicity & closure -/

private lemma dyadic_sub_mul_mono (a b c d : S_mo_488782.Dyadic)
    (hab : dyadicLt a b) (hcd : dyadicLt c d) :
    dyadicLt (dyadicSub (dyadicMul b c) (dyadicMul a c))
             (dyadicSub (dyadicMul b d) (dyadicMul a d)) := by
  unfold dyadicLt dyadicSub dyadicAdd dyadicNeg dyadicMul at *
  dsimp only at *
  apply int_lt_of_sub_pos
  have hdiff :
      ((b.1 * d.1 * intPow2 (a.2 + d.2) + -(a.1 * d.1) * intPow2 (b.2 + d.2)) *
          intPow2 (b.2 + c.2 + (a.2 + c.2))) +
        -((b.1 * c.1 * intPow2 (a.2 + c.2) + -(a.1 * c.1) * intPow2 (b.2 + c.2)) *
          intPow2 (b.2 + d.2 + (a.2 + d.2))) =
      (b.1 * intPow2 a.2 + -(a.1 * intPow2 b.2)) *
        (d.1 * intPow2 c.2 + -(c.1 * intPow2 d.2)) *
        (intPow2 (a.2 + b.2) * intPow2 (c.2 + d.2)) := by
    simp only [intPow2_add]
    generalize intPow2 a.2 = pa
    generalize intPow2 b.2 = pb
    generalize intPow2 c.2 = pc
    generalize intPow2 d.2 = pd
    have hL : (b.1 * d.1 * (pa * pd) + -(a.1 * d.1) * (pb * pd)) * (pb * pc * (pa * pc)) =
        (b.1 * pa + -(a.1 * pb)) * (d.1 * pc) * (pa * pb * (pc * pd)) := by
      simp only [Int.add_mul, Int.neg_mul]
      congr 1
      · ac_rfl
      · congr 1; ac_rfl
    have hR : (b.1 * c.1 * (pa * pc) + -(a.1 * c.1) * (pb * pc)) * (pb * pd * (pa * pd)) =
        (b.1 * pa + -(a.1 * pb)) * (c.1 * pd) * (pa * pb * (pc * pd)) := by
      simp only [Int.add_mul, Int.neg_mul]
      congr 1
      · ac_rfl
      · congr 1; ac_rfl
    rw [hL, hR]
    simp only [Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul]
  rw [hdiff]
  exact Int.mul_pos
    (Int.mul_pos (int_sub_pos_of_lt hab) (int_sub_pos_of_lt hcd))
    (Int.mul_pos (intPow2_pos (a.2 + b.2)) (intPow2_pos (c.2 + d.2)))

private lemma dyadic_multOpt_right (a b c d1 d2 : S_mo_488782.Dyadic)
    (hac : dyadicLt a c) (hd : dyadicLt d1 d2) :
    dyadicLt
      (dyadicSub (dyadicAdd (dyadicMul a b) (dyadicMul c d1)) (dyadicMul a d1))
      (dyadicSub (dyadicAdd (dyadicMul a b) (dyadicMul c d2)) (dyadicMul a d2)) := by
  unfold dyadicLt dyadicSub dyadicAdd dyadicNeg dyadicMul at *
  dsimp only at *
  apply int_lt_of_sub_pos
  have hdiff :
      (((a.1 * b.1 * intPow2 (c.2 + d2.2) + c.1 * d2.1 * intPow2 (a.2 + b.2)) *
          intPow2 (a.2 + d2.2) + -(a.1 * d2.1) * intPow2 (a.2 + b.2 + (c.2 + d2.2))) *
          intPow2 (a.2 + b.2 + (c.2 + d1.2) + (a.2 + d1.2))) +
        -((((a.1 * b.1 * intPow2 (c.2 + d1.2) + c.1 * d1.1 * intPow2 (a.2 + b.2)) *
          intPow2 (a.2 + d1.2) + -(a.1 * d1.1) * intPow2 (a.2 + b.2 + (c.2 + d1.2))) *
          intPow2 (a.2 + b.2 + (c.2 + d2.2) + (a.2 + d2.2)))) =
      (c.1 * intPow2 a.2 + -(a.1 * intPow2 c.2)) *
        (d2.1 * intPow2 d1.2 + -(d1.1 * intPow2 d2.2)) *
        (intPow2 (a.2 + b.2) * intPow2 (a.2 + b.2) * intPow2 (a.2 + c.2) * intPow2 (d1.2 + d2.2)) := by
    simp only [intPow2_add]
    generalize intPow2 a.2 = pa
    generalize intPow2 b.2 = pb
    generalize intPow2 c.2 = pc
    generalize intPow2 d1.2 = p1
    generalize intPow2 d2.2 = p2
    let K := pa * pb * (pa * pb) * (pa * pc) * (p1 * p2)
    have hA : a.1 * b.1 * (pc * p2) * (pa * p2) * (pa * pb * (pc * p1) * (pa * p1)) =
        a.1 * b.1 * (pc * p1) * (pa * p1) * (pa * pb * (pc * p2) * (pa * p2)) := by ac_rfl
    have hC2 : c.1 * d2.1 * (pa * pb) * (pa * p2) * (pa * pb * (pc * p1) * (pa * p1)) =
        c.1 * pa * (d2.1 * p1) * K := by dsimp only [K]; ac_rfl
    have hA2 : a.1 * d2.1 * (pa * pb * (pc * p2)) * (pa * pb * (pc * p1) * (pa * p1)) =
        a.1 * pc * (d2.1 * p1) * K := by dsimp only [K]; ac_rfl
    have hC1 : c.1 * d1.1 * (pa * pb) * (pa * p1) * (pa * pb * (pc * p2) * (pa * p2)) =
        c.1 * pa * (d1.1 * p2) * K := by dsimp only [K]; ac_rfl
    have hA1 : a.1 * d1.1 * (pa * pb * (pc * p1)) * (pa * pb * (pc * p2) * (pa * p2)) =
        a.1 * pc * (d1.1 * p2) * K := by dsimp only [K]; ac_rfl
    simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg]
    rw [hA, hC2, hA2, hC1, hA1]
    generalize a.1 * b.1 * (pc * p1) * (pa * p1) * (pa * pb * (pc * p2) * (pa * p2)) = T
    generalize c.1 * pa * (d2.1 * p1) * K = X1
    generalize a.1 * pc * (d2.1 * p1) * K = X2
    generalize c.1 * pa * (d1.1 * p2) * K = Y1
    generalize a.1 * pc * (d1.1 * p2) * K = Y2
    have cancelT : (T + X1 + -X2) + (-T + -Y1 + Y2) = X1 + -X2 + (-Y1 + Y2) := by
      rw [Int.add_assoc (T + X1), Int.add_comm (-X2), ← Int.add_assoc (T + X1)]
      rw [Int.add_assoc T X1, Int.add_comm X1 (-T + -Y1 + Y2)]
      rw [← Int.add_assoc T (-T + -Y1 + Y2), ← Int.add_assoc T (-T + -Y1),
        ← Int.add_assoc T (-T), Int.add_right_neg, Int.zero_add]
      ac_rfl
    exact cancelT
  rw [hdiff]
  exact Int.mul_pos
    (Int.mul_pos (int_sub_pos_of_lt hac) (int_sub_pos_of_lt hd))
    (Int.mul_pos
      (Int.mul_pos (Int.mul_pos (intPow2_pos _) (intPow2_pos _)) (intPow2_pos _))
      (intPow2_pos _))

private lemma dyadic_multOpt_left (a1 a2 b c d : S_mo_488782.Dyadic)
    (ha : dyadicLt a1 a2) (hdb : dyadicLt d b) :
    dyadicLt
      (dyadicSub (dyadicAdd (dyadicMul a1 b) (dyadicMul c d)) (dyadicMul a1 d))
      (dyadicSub (dyadicAdd (dyadicMul a2 b) (dyadicMul c d)) (dyadicMul a2 d)) := by
  unfold dyadicLt dyadicSub dyadicAdd dyadicNeg dyadicMul at *
  dsimp only at *
  apply int_lt_of_sub_pos
  have hdiff :
      (((a2.1 * b.1 * intPow2 (c.2 + d.2) + c.1 * d.1 * intPow2 (a2.2 + b.2)) *
          intPow2 (a2.2 + d.2) + -(a2.1 * d.1) * intPow2 (a2.2 + b.2 + (c.2 + d.2))) *
          intPow2 (a1.2 + b.2 + (c.2 + d.2) + (a1.2 + d.2))) +
        -((((a1.1 * b.1 * intPow2 (c.2 + d.2) + c.1 * d.1 * intPow2 (a1.2 + b.2)) *
          intPow2 (a1.2 + d.2) + -(a1.1 * d.1) * intPow2 (a1.2 + b.2 + (c.2 + d.2))) *
          intPow2 (a2.2 + b.2 + (c.2 + d.2) + (a2.2 + d.2)))) =
      (a2.1 * intPow2 a1.2 + -(a1.1 * intPow2 a2.2)) *
        (b.1 * intPow2 d.2 + -(d.1 * intPow2 b.2)) *
        (intPow2 (a1.2 + a2.2) * intPow2 (b.2 + d.2) * intPow2 (c.2 + d.2) * intPow2 (c.2 + d.2)) := by
    simp only [intPow2_add]
    generalize intPow2 a1.2 = p1
    generalize intPow2 a2.2 = p2
    generalize intPow2 b.2 = pb
    generalize intPow2 c.2 = pc
    generalize intPow2 d.2 = pd
    let K := p1 * p2 * (pb * pd) * (pc * pd) * (pc * pd)
    have hC : c.1 * d.1 * (p2 * pb) * (p2 * pd) * (p1 * pb * (pc * pd) * (p1 * pd)) =
        c.1 * d.1 * (p1 * pb) * (p1 * pd) * (p2 * pb * (pc * pd) * (p2 * pd)) := by ac_rfl
    have hB2 : a2.1 * b.1 * (pc * pd) * (p2 * pd) * (p1 * pb * (pc * pd) * (p1 * pd)) =
        a2.1 * p1 * (b.1 * pd) * K := by dsimp only [K]; ac_rfl
    have hD2 : a2.1 * d.1 * (p2 * pb * (pc * pd)) * (p1 * pb * (pc * pd) * (p1 * pd)) =
        a2.1 * p1 * (d.1 * pb) * K := by dsimp only [K]; ac_rfl
    have hB1 : a1.1 * b.1 * (pc * pd) * (p1 * pd) * (p2 * pb * (pc * pd) * (p2 * pd)) =
        a1.1 * p2 * (b.1 * pd) * K := by dsimp only [K]; ac_rfl
    have hD1 : a1.1 * d.1 * (p1 * pb * (pc * pd)) * (p2 * pb * (pc * pd) * (p2 * pd)) =
        a1.1 * p2 * (d.1 * pb) * K := by dsimp only [K]; ac_rfl
    simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg]
    rw [hC, hB2, hD2, hB1, hD1]
    generalize c.1 * d.1 * (p1 * pb) * (p1 * pd) * (p2 * pb * (pc * pd) * (p2 * pd)) = T
    generalize a2.1 * p1 * (b.1 * pd) * K = X1
    generalize a2.1 * p1 * (d.1 * pb) * K = X2
    generalize a1.1 * p2 * (b.1 * pd) * K = Y1
    generalize a1.1 * p2 * (d.1 * pb) * K = Y2
    have cancelT : (X1 + T + -X2) + (-Y1 + -T + Y2) = X1 + -X2 + (-Y1 + Y2) := by
      rw [Int.add_comm X1 T, Int.add_comm (-Y1) (-T)]
      rw [Int.add_assoc (T + X1), Int.add_comm (-X2), ← Int.add_assoc (T + X1)]
      rw [Int.add_assoc T X1, Int.add_comm X1 (-T + -Y1 + Y2)]
      rw [← Int.add_assoc T (-T + -Y1 + Y2), ← Int.add_assoc T (-T + -Y1),
        ← Int.add_assoc T (-T), Int.add_right_neg, Int.zero_add]
      ac_rfl
    rw [cancelT]; ac_rfl
  rw [hdiff]
  exact Int.mul_pos
    (Int.mul_pos (int_sub_pos_of_lt ha) (int_sub_pos_of_lt hdb))
    (Int.mul_pos
      (Int.mul_pos (Int.mul_pos (intPow2_pos _) (intPow2_pos _)) (intPow2_pos _))
      (intPow2_pos _))

private lemma dyadic_multOpt_left_rev (a1 a2 b c d : S_mo_488782.Dyadic)
    (ha : dyadicLt a1 a2) (hbd : dyadicLt b d) :
    dyadicLt
      (dyadicSub (dyadicAdd (dyadicMul a2 b) (dyadicMul c d)) (dyadicMul a2 d))
      (dyadicSub (dyadicAdd (dyadicMul a1 b) (dyadicMul c d)) (dyadicMul a1 d)) := by
  unfold dyadicLt dyadicSub dyadicAdd dyadicNeg dyadicMul at *
  dsimp only at *
  apply int_lt_of_sub_pos
  have hdiff :
      (((a1.1 * b.1 * intPow2 (c.2 + d.2) + c.1 * d.1 * intPow2 (a1.2 + b.2)) *
          intPow2 (a1.2 + d.2) + -(a1.1 * d.1) * intPow2 (a1.2 + b.2 + (c.2 + d.2))) *
          intPow2 (a2.2 + b.2 + (c.2 + d.2) + (a2.2 + d.2))) +
        -((((a2.1 * b.1 * intPow2 (c.2 + d.2) + c.1 * d.1 * intPow2 (a2.2 + b.2)) *
          intPow2 (a2.2 + d.2) + -(a2.1 * d.1) * intPow2 (a2.2 + b.2 + (c.2 + d.2))) *
          intPow2 (a1.2 + b.2 + (c.2 + d.2) + (a1.2 + d.2)))) =
      (a2.1 * intPow2 a1.2 + -(a1.1 * intPow2 a2.2)) *
        (d.1 * intPow2 b.2 + -(b.1 * intPow2 d.2)) *
        (intPow2 (a1.2 + a2.2) * intPow2 (b.2 + d.2) * intPow2 (c.2 + d.2) * intPow2 (c.2 + d.2)) := by
    simp only [intPow2_add]
    generalize intPow2 a1.2 = p1
    generalize intPow2 a2.2 = p2
    generalize intPow2 b.2 = pb
    generalize intPow2 c.2 = pc
    generalize intPow2 d.2 = pd
    let K := p1 * p2 * (pb * pd) * (pc * pd) * (pc * pd)
    have hC : c.1 * d.1 * (p1 * pb) * (p1 * pd) * (p2 * pb * (pc * pd) * (p2 * pd)) =
        c.1 * d.1 * (p2 * pb) * (p2 * pd) * (p1 * pb * (pc * pd) * (p1 * pd)) := by ac_rfl
    have hB1 : a1.1 * b.1 * (pc * pd) * (p1 * pd) * (p2 * pb * (pc * pd) * (p2 * pd)) =
        a1.1 * p2 * (b.1 * pd) * K := by dsimp only [K]; ac_rfl
    have hD1 : a1.1 * d.1 * (p1 * pb * (pc * pd)) * (p2 * pb * (pc * pd) * (p2 * pd)) =
        a1.1 * p2 * (d.1 * pb) * K := by dsimp only [K]; ac_rfl
    have hB2 : a2.1 * b.1 * (pc * pd) * (p2 * pd) * (p1 * pb * (pc * pd) * (p1 * pd)) =
        a2.1 * p1 * (b.1 * pd) * K := by dsimp only [K]; ac_rfl
    have hD2 : a2.1 * d.1 * (p2 * pb * (pc * pd)) * (p1 * pb * (pc * pd) * (p1 * pd)) =
        a2.1 * p1 * (d.1 * pb) * K := by dsimp only [K]; ac_rfl
    simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg]
    rw [hC, hB1, hD1, hB2, hD2]
    generalize c.1 * d.1 * (p2 * pb) * (p2 * pd) * (p1 * pb * (pc * pd) * (p1 * pd)) = T
    generalize a1.1 * p2 * (b.1 * pd) * K = X1
    generalize a1.1 * p2 * (d.1 * pb) * K = X2
    generalize a2.1 * p1 * (b.1 * pd) * K = Y1
    generalize a2.1 * p1 * (d.1 * pb) * K = Y2
    have cancelT : (X1 + T + -X2) + (-Y1 + -T + Y2) = X1 + -X2 + (-Y1 + Y2) := by
      rw [Int.add_comm X1 T, Int.add_comm (-Y1) (-T)]
      rw [Int.add_assoc (T + X1), Int.add_comm (-X2), ← Int.add_assoc (T + X1)]
      rw [Int.add_assoc T X1, Int.add_comm X1 (-T + -Y1 + Y2)]
      rw [← Int.add_assoc T (-T + -Y1 + Y2), ← Int.add_assoc T (-T + -Y1),
        ← Int.add_assoc T (-T), Int.add_right_neg, Int.zero_add]
      ac_rfl
    rw [cancelT]; ac_rfl
  rw [hdiff]
  exact Int.mul_pos
    (Int.mul_pos (int_sub_pos_of_lt ha) (int_sub_pos_of_lt hbd))
    (Int.mul_pos
      (Int.mul_pos (Int.mul_pos (intPow2_pos _) (intPow2_pos _)) (intPow2_pos _))
      (intPow2_pos _))

private lemma dyadic_multOpt_right_rev (a b c d1 d2 : S_mo_488782.Dyadic)
    (hca : dyadicLt c a) (hd : dyadicLt d1 d2) :
    dyadicLt
      (dyadicSub (dyadicAdd (dyadicMul a b) (dyadicMul c d2)) (dyadicMul a d2))
      (dyadicSub (dyadicAdd (dyadicMul a b) (dyadicMul c d1)) (dyadicMul a d1)) := by
  unfold dyadicLt dyadicSub dyadicAdd dyadicNeg dyadicMul at *
  dsimp only at *
  apply int_lt_of_sub_pos
  have hdiff :
      (((a.1 * b.1 * intPow2 (c.2 + d1.2) + c.1 * d1.1 * intPow2 (a.2 + b.2)) *
          intPow2 (a.2 + d1.2) + -(a.1 * d1.1) * intPow2 (a.2 + b.2 + (c.2 + d1.2))) *
          intPow2 (a.2 + b.2 + (c.2 + d2.2) + (a.2 + d2.2))) +
        -((((a.1 * b.1 * intPow2 (c.2 + d2.2) + c.1 * d2.1 * intPow2 (a.2 + b.2)) *
          intPow2 (a.2 + d2.2) + -(a.1 * d2.1) * intPow2 (a.2 + b.2 + (c.2 + d2.2))) *
          intPow2 (a.2 + b.2 + (c.2 + d1.2) + (a.2 + d1.2)))) =
      (a.1 * intPow2 c.2 + -(c.1 * intPow2 a.2)) *
        (d2.1 * intPow2 d1.2 + -(d1.1 * intPow2 d2.2)) *
        (intPow2 (a.2 + b.2) * intPow2 (a.2 + b.2) * intPow2 (a.2 + c.2) * intPow2 (d1.2 + d2.2)) := by
    simp only [intPow2_add]
    generalize intPow2 a.2 = pa
    generalize intPow2 b.2 = pb
    generalize intPow2 c.2 = pc
    generalize intPow2 d1.2 = p1
    generalize intPow2 d2.2 = p2
    let K := pa * pb * (pa * pb) * (pa * pc) * (p1 * p2)
    have hA : a.1 * b.1 * (pc * p1) * (pa * p1) * (pa * pb * (pc * p2) * (pa * p2)) =
        a.1 * b.1 * (pc * p2) * (pa * p2) * (pa * pb * (pc * p1) * (pa * p1)) := by ac_rfl
    have hC1 : c.1 * d1.1 * (pa * pb) * (pa * p1) * (pa * pb * (pc * p2) * (pa * p2)) =
        c.1 * pa * (d1.1 * p2) * K := by dsimp only [K]; ac_rfl
    have hA1 : a.1 * d1.1 * (pa * pb * (pc * p1)) * (pa * pb * (pc * p2) * (pa * p2)) =
        a.1 * pc * (d1.1 * p2) * K := by dsimp only [K]; ac_rfl
    have hC2 : c.1 * d2.1 * (pa * pb) * (pa * p2) * (pa * pb * (pc * p1) * (pa * p1)) =
        c.1 * pa * (d2.1 * p1) * K := by dsimp only [K]; ac_rfl
    have hA2 : a.1 * d2.1 * (pa * pb * (pc * p2)) * (pa * pb * (pc * p1) * (pa * p1)) =
        a.1 * pc * (d2.1 * p1) * K := by dsimp only [K]; ac_rfl
    simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg]
    rw [hA, hC1, hA1, hC2, hA2]
    generalize a.1 * b.1 * (pc * p2) * (pa * p2) * (pa * pb * (pc * p1) * (pa * p1)) = T
    generalize c.1 * pa * (d1.1 * p2) * K = X1
    generalize a.1 * pc * (d1.1 * p2) * K = X2
    generalize c.1 * pa * (d2.1 * p1) * K = Y1
    generalize a.1 * pc * (d2.1 * p1) * K = Y2
    have cancelT : (T + X1 + -X2) + (-T + -Y1 + Y2) = X1 + -X2 + (-Y1 + Y2) := by
      rw [Int.add_assoc (T + X1), Int.add_comm (-X2), ← Int.add_assoc (T + X1)]
      rw [Int.add_assoc T X1, Int.add_comm X1 (-T + -Y1 + Y2)]
      rw [← Int.add_assoc T (-T + -Y1 + Y2), ← Int.add_assoc T (-T + -Y1),
        ← Int.add_assoc T (-T), Int.add_right_neg, Int.zero_add]
      ac_rfl
    rw [cancelT]; ac_rfl
  rw [hdiff]
  exact Int.mul_pos
    (Int.mul_pos (int_sub_pos_of_lt hca) (int_sub_pos_of_lt hd))
    (Int.mul_pos
      (Int.mul_pos (Int.mul_pos (intPow2_pos _) (intPow2_pos _)) (intPow2_pos _))
      (intPow2_pos _))

private lemma dyadicLt_trans' {a b c : S_mo_488782.Dyadic} (h1 : dyadicLt a b) (h2 : dyadicLt b c) :
    dyadicLt a c := by
  unfold dyadicLt at *
  apply int_lt_of_mul_lt_mul_right (c := intPow2 b.2) _ (intPow2_pos b.2)
  have h1' := int_mul_lt_mul_right h1 (intPow2_pos c.2)
  have h2' := int_mul_lt_mul_right h2 (intPow2_pos a.2)
  have eq1 : a.1 * intPow2 c.2 * intPow2 b.2 = a.1 * intPow2 b.2 * intPow2 c.2 := by ac_rfl
  have eq2 : b.1 * intPow2 a.2 * intPow2 c.2 = b.1 * intPow2 c.2 * intPow2 a.2 := by ac_rfl
  have eq3 : c.1 * intPow2 b.2 * intPow2 a.2 = c.1 * intPow2 a.2 * intPow2 b.2 := by ac_rfl
  rw [eq1, eq3.symm]
  exact Int.lt_trans h1' (by rw [eq2]; exact h2')

private lemma part4 :
    (∀ s t : SignSeq, signLt s t ↔ dyadicLt (evalSignSeq s) (evalSignSeq t)) ∧
    (∀ p s : SignSeq, (IsLeftOpt p s ∨ IsRightOpt p s) → p.length < s.length) ∧
    (∀ x y xL xR yL yR : SignSeq,
      IsLeftOpt xL x → IsRightOpt xR x → IsLeftOpt yL y → IsRightOpt yR y →
      dyadicLt (multOpt xL y x yL) (multOpt xL y x yR) ∧
      dyadicLt (multOpt xL y x yL) (multOpt xR y x yL) ∧
      dyadicLt (multOpt xR y x yR) (multOpt xL y x yR) ∧
      dyadicLt (multOpt xR y x yR) (multOpt xR y x yL)) ∧
    (∀ x y z w : SignSeq, signLt x y → signLt z w →
      dyadicLt
        (dyadicSub (dyadicMul (evalSignSeq y) (evalSignSeq z))
          (dyadicMul (evalSignSeq x) (evalSignSeq z)))
        (dyadicSub (dyadicMul (evalSignSeq y) (evalSignSeq w))
          (dyadicMul (evalSignSeq x) (evalSignSeq w)))) := by
  refine ⟨signLt_iff_dyadicLt, opt_length_lt, ?_, ?_⟩
  · intro x y xL xR yL yR hxL hxR hyL hyR
    have exL : dyadicLt (evalSignSeq xL) (evalSignSeq x) := (signLt_iff_dyadicLt xL x).1 hxL.2
    have exR : dyadicLt (evalSignSeq x) (evalSignSeq xR) := (signLt_iff_dyadicLt x xR).1 hxR.2
    have eyL : dyadicLt (evalSignSeq yL) (evalSignSeq y) := (signLt_iff_dyadicLt yL y).1 hyL.2
    have eyR : dyadicLt (evalSignSeq y) (evalSignSeq yR) := (signLt_iff_dyadicLt y yR).1 hyR.2
    have exLR : dyadicLt (evalSignSeq xL) (evalSignSeq xR) := dyadicLt_trans' exL exR
    have eyLR : dyadicLt (evalSignSeq yL) (evalSignSeq yR) := dyadicLt_trans' eyL eyR
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact dyadic_multOpt_right _ _ _ _ _ exL eyLR
    · exact dyadic_multOpt_left _ _ _ _ _ exLR eyL
    · exact dyadic_multOpt_left_rev _ _ _ _ _ exLR eyR
    · exact dyadic_multOpt_right_rev _ _ _ _ _ exR eyLR
  · intro x y z w hxy hzw
    exact dyadic_sub_mul_mono _ _ _ _
      ((signLt_iff_dyadicLt x y).1 hxy) ((signLt_iff_dyadicLt z w).1 hzw)

end OMA.P_mo_488782

theorem OMA.solution : type_of% @OMA.S_mo_488782.main :=
  ⟨OMA.P_mo_488782.part1, OMA.P_mo_488782.part2, OMA.P_mo_488782.part3, OMA.P_mo_488782.part4⟩
