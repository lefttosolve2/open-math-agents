import OMAStatements.S_mo_426934

namespace OMA.P_mo_426934

open OMA.S_mo_426934

/-!
# Proof for MO-426934: Homology of Blow-Ups of Projective Space P^n
-/

-- ============================================================================
-- Section 1: General Blow-Up Betti Number Duality (Parts 1 & 2)
-- ============================================================================

private lemma foldl_add_shift (l : List Nat) (f : Nat → Nat) (a : Nat) :
    l.foldl (fun acc t => acc + f t) a = a + l.foldl (fun acc t => acc + f t) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + f x), ih (f x), Nat.add_assoc]

private lemma foldl_congr (l : List Nat) (f g : Nat → Nat)
    (h : ∀ t, t ∈ l → f t = g t) :
    l.foldl (fun acc t => acc + f t) 0 = l.foldl (fun acc t => acc + g t) 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift xs f (f x), foldl_add_shift xs g (g x)]
    rw [h x (List.mem_cons_self), ih (fun t ht => h t (List.mem_cons_of_mem x ht))]

private lemma foldl_range_zero (m : Nat) (f : Nat → Nat) (hf : ∀ t, t < m → f t = 0) :
    (List.range m).foldl (fun acc t => acc + f t) 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih (fun t ht => hf t (Nat.lt_succ_of_lt ht)), hf m (Nat.lt_succ_self m)]

private lemma foldl_range_interval (m lo hi : Nat) :
    (List.range m).foldl (fun acc t => acc + if lo ≤ t ∧ t < hi then 1 else 0) 0 =
      Nat.min m hi - lo := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, ih]
    if h : lo ≤ m ∧ m < hi then
      rw [if_pos h]
      simp only [Nat.min_def]
      split <;> split <;> omega
    else
      rw [if_neg h]
      simp only [Nat.min_def]
      split <;> split <;> omega

private theorem part1_betti_duality (n d k : Nat) (hn : 3 ≤ n) (hd : d ≤ n - 2) :
    blowupSeqBetti n [d] k = blowupSeqBetti n [n - 2 - d] k := by
  dsimp only [blowupSeqBetti, List.foldl_cons, List.foldl_nil, blowupBettiStep]
  congr 1
  if heven : k % 2 = 0 then
    let q := k / 2
    have hk : k = 2 * q := by omega
    have hstep : ∀ d' m,
        (List.range m).foldl
          (fun acc t => acc + if 2 * (t + 1) ≤ k then projBetti d' (k - 2 * (t + 1)) else 0) 0 =
        Nat.min m q - (q - d' - 1) := by
      intro d' m
      rw [← foldl_range_interval m (q - d' - 1) q]
      apply foldl_congr
      intro t _
      dsimp only [projBetti]
      if h1 : 2 * (t + 1) ≤ k then
        if h2 : (k - 2 * (t + 1)) % 2 = 0 ∧ (k - 2 * (t + 1)) / 2 ≤ d' then
          have h3 : q - d' - 1 ≤ t ∧ t < q := by omega
          simp only [h1, h2, h3, ↓reduceIte]
        else
          have h3 : ¬ (q - d' - 1 ≤ t ∧ t < q) := by omega
          simp only [h1, h2, h3, ↓reduceIte]
      else
        have h3 : ¬ (q - d' - 1 ≤ t ∧ t < q) := by omega
        simp only [h1, h3, ↓reduceIte]
    rw [hstep d (n - d - 1), hstep (n - 2 - d) (n - (n - 2 - d) - 1)]
    simp only [Nat.min_def]
    split <;> split <;> omega
  else
    rw [foldl_range_zero, foldl_range_zero]
    · intro t _
      dsimp only [projBetti]
      if h1 : 2 * (t + 1) ≤ k then
        have hmod : ¬ ((k - 2 * (t + 1)) % 2 = 0 ∧ (k - 2 * (t + 1)) / 2 ≤ n - 2 - d) := by omega
        simp only [h1, hmod, ↓reduceIte]
      else
        simp only [h1, ↓reduceIte]
    · intro t _
      dsimp only [projBetti]
      if h1 : 2 * (t + 1) ≤ k then
        have hmod : ¬ ((k - 2 * (t + 1)) % 2 = 0 ∧ (k - 2 * (t + 1)) / 2 ≤ d) := by omega
        simp only [h1, hmod, ↓reduceIte]
      else
        simp only [h1, ↓reduceIte]

private theorem part2_p3_betti :
    blowupSeqBetti 3 [0] 0 = 1 ∧
    blowupSeqBetti 3 [0] 2 = 2 ∧
    blowupSeqBetti 3 [0] 4 = 2 ∧
    blowupSeqBetti 3 [0] 6 = 1 ∧
    ∀ k : Nat, blowupSeqBetti 3 [0] k = blowupSeqBetti 3 [1] k :=
  ⟨rfl, rfl, rfl, rfl, fun k => part1_betti_duality 3 0 k (by omega) (by omega)⟩

-- ============================================================================
-- Section 2: Constructive Integral Domain Algebra Helpers
-- ============================================================================

private lemma dom_zero_add (R : IntDomainS) (a : R.R) : R.add R.zero a = a :=
  Eq.trans (R.add_comm R.zero a) (R.add_zero a)

private lemma dom_one_mul (R : IntDomainS) (a : R.R) : R.mul R.one a = a :=
  Eq.trans (R.mul_comm R.one a) (R.mul_one a)

private lemma dom_add_cancel_right (R : IntDomainS) {a b c : R.R}
    (h : R.add a c = R.add b c) : a = b := by
  have h1 := congrArg (fun u => R.add u (R.neg c)) h
  rw [R.add_assoc, R.add_assoc, R.add_neg, R.add_zero, R.add_zero] at h1
  exact h1

private lemma dom_neg_add (R : IntDomainS) (a : R.R) : R.add (R.neg a) a = R.zero :=
  Eq.trans (R.add_comm (R.neg a) a) (R.add_neg a)

private lemma dom_neg_unique (R : IntDomainS) {a b : R.R} (h : R.add a b = R.zero) :
    b = R.neg a := by
  apply dom_add_cancel_right R (c := a)
  rw [R.add_comm b a, h, dom_neg_add]

private lemma dom_neg_zero (R : IntDomainS) : R.neg R.zero = R.zero :=
  (dom_neg_unique R (R.add_zero R.zero)).symm

private lemma dom_neg_neg (R : IntDomainS) (a : R.R) : R.neg (R.neg a) = a :=
  (dom_neg_unique R (dom_neg_add R a)).symm

private lemma dom_neg_add_distrib (R : IntDomainS) (a b : R.R) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm
  apply dom_neg_unique R
  calc
    R.add (R.add a b) (R.add (R.neg a) (R.neg b))
        = R.add a (R.add (R.add b (R.neg a)) (R.neg b)) := by rw [R.add_assoc, ← R.add_assoc b]
    _ = R.add a (R.add (R.add (R.neg a) b) (R.neg b)) := by rw [R.add_comm b (R.neg a)]
    _ = R.add (R.add a (R.neg a)) (R.add b (R.neg b)) := by rw [R.add_assoc (R.neg a), ← R.add_assoc]
    _ = R.zero := by rw [R.add_neg, R.add_neg, R.add_zero]

private lemma dom_right_distrib (R : IntDomainS) (a b c : R.R) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private lemma dom_mul_zero (R : IntDomainS) (a : R.R) : R.mul a R.zero = R.zero := by
  apply dom_add_cancel_right R (c := R.mul a R.zero)
  rw [← R.left_distrib, R.add_zero, dom_zero_add]

private lemma dom_zero_mul (R : IntDomainS) (a : R.R) : R.mul R.zero a = R.zero :=
  Eq.trans (R.mul_comm R.zero a) (dom_mul_zero R a)

private lemma dom_mul_neg (R : IntDomainS) (a b : R.R) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply dom_neg_unique R
  rw [← R.left_distrib, R.add_neg, dom_mul_zero]

private lemma dom_neg_mul (R : IntDomainS) (a b : R.R) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, dom_mul_neg, R.mul_comm]

private lemma graded6_ext {A : Type} {x y : Graded6 A}
    (h0 : x.c0 = y.c0) (h2a : x.c2a = y.c2a) (h2b : x.c2b = y.c2b)
    (h4a : x.c4a = y.c4a) (h4b : x.c4b = y.c4b) (h6 : x.c6 = y.c6) : x = y := by
  cases x; cases y; congr

-- ============================================================================
-- Section 3: Ring Axioms & Poincare Duality for H*(Bl_p P^3) and H*(Bl_L P^3)
-- ============================================================================

private lemma blPt_mul_assoc (R : IntDomainS) (x y z : Graded6 R.R) :
    mulBlPt R (mulBlPt R x y) z = mulBlPt R x (mulBlPt R y z) := by
  have : Std.Associative R.add := ⟨R.add_assoc⟩
  have : Std.Commutative R.add := ⟨R.add_comm⟩
  have : Std.Associative R.mul := ⟨R.mul_assoc⟩
  have : Std.Commutative R.mul := ⟨R.mul_comm⟩
  apply graded6_ext <;> dsimp only [mulBlPt]
  · exact R.mul_assoc _ _ _
  · simp only [R.left_distrib, dom_right_distrib, R.mul_assoc]; ac_rfl
  · simp only [R.left_distrib, dom_right_distrib, R.mul_assoc]; ac_rfl
  · simp only [R.left_distrib, dom_right_distrib, R.mul_assoc]; ac_rfl
  · simp only [R.left_distrib, dom_right_distrib, R.mul_assoc]; ac_rfl
  · simp only [R.left_distrib, dom_right_distrib, R.mul_assoc]; ac_rfl

private lemma blPt_mul_comm (R : IntDomainS) (x y : Graded6 R.R) :
    mulBlPt R x y = mulBlPt R y x := by
  have : Std.Associative R.add := ⟨R.add_assoc⟩
  have : Std.Commutative R.add := ⟨R.add_comm⟩
  have : Std.Associative R.mul := ⟨R.mul_assoc⟩
  have : Std.Commutative R.mul := ⟨R.mul_comm⟩
  apply graded6_ext <;> dsimp only [mulBlPt] <;> ac_rfl

private lemma blPt_mul_one (R : IntDomainS) (x : Graded6 R.R) :
    mulBlPt R x (one6 R) = x := by
  apply graded6_ext <;> dsimp only [mulBlPt, one6] <;>
    simp only [R.mul_one, dom_mul_zero, R.add_zero, dom_zero_add]

private lemma blPt_left_distrib (R : IntDomainS) (x y z : Graded6 R.R) :
    mulBlPt R x (add6 R y z) = add6 R (mulBlPt R x y) (mulBlPt R x z) := by
  have : Std.Associative R.add := ⟨R.add_assoc⟩
  have : Std.Commutative R.add := ⟨R.add_comm⟩
  apply graded6_ext <;> dsimp only [mulBlPt, add6] <;>
    simp only [R.left_distrib] <;> ac_rfl

private lemma blLine_mul_assoc (R : IntDomainS) (x y z : Graded6 R.R) :
    mulBlLine R (mulBlLine R x y) z = mulBlLine R x (mulBlLine R y z) := by
  have : Std.Associative R.add := ⟨R.add_assoc⟩
  have : Std.Commutative R.add := ⟨R.add_comm⟩
  have : Std.Associative R.mul := ⟨R.mul_assoc⟩
  have : Std.Commutative R.mul := ⟨R.mul_comm⟩
  apply graded6_ext <;> dsimp only [mulBlLine]
  · exact R.mul_assoc _ _ _
  · simp only [R.left_distrib, dom_right_distrib, R.mul_assoc]; ac_rfl
  · simp only [R.left_distrib, dom_right_distrib, R.mul_assoc]; ac_rfl
  · simp only [R.left_distrib, dom_right_distrib, dom_neg_add_distrib, dom_mul_neg,
      dom_neg_mul, R.mul_assoc]; ac_rfl
  · simp only [R.left_distrib, dom_right_distrib, R.mul_assoc]; ac_rfl
  · simp only [R.left_distrib, dom_right_distrib, dom_neg_add_distrib, dom_mul_neg,
      dom_neg_mul, R.mul_assoc]; ac_rfl

private lemma blLine_mul_comm (R : IntDomainS) (x y : Graded6 R.R) :
    mulBlLine R x y = mulBlLine R y x := by
  have : Std.Associative R.add := ⟨R.add_assoc⟩
  have : Std.Commutative R.add := ⟨R.add_comm⟩
  have : Std.Associative R.mul := ⟨R.mul_assoc⟩
  have : Std.Commutative R.mul := ⟨R.mul_comm⟩
  apply graded6_ext <;> dsimp only [mulBlLine]
  · ac_rfl
  · ac_rfl
  · ac_rfl
  · ac_rfl
  · ac_rfl
  · simp only [dom_neg_add_distrib]; ac_rfl

private lemma blLine_mul_one (R : IntDomainS) (x : Graded6 R.R) :
    mulBlLine R x (one6 R) = x := by
  apply graded6_ext <;> dsimp only [mulBlLine, one6] <;>
    simp only [R.mul_one, dom_mul_zero, dom_neg_zero, R.add_zero, dom_zero_add]

private lemma blLine_left_distrib (R : IntDomainS) (x y z : Graded6 R.R) :
    mulBlLine R x (add6 R y z) = add6 R (mulBlLine R x y) (mulBlLine R x z) := by
  have : Std.Associative R.add := ⟨R.add_assoc⟩
  have : Std.Commutative R.add := ⟨R.add_comm⟩
  apply graded6_ext <;> dsimp only [mulBlLine, add6] <;>
    simp only [R.left_distrib, dom_neg_add_distrib] <;> ac_rfl

private lemma blPt_poincare (R : IntDomainS) (x : Graded6 R.R)
    (hx : IsDeg2 R x) (hpair : ∀ y, IsDeg4 R y → (mulBlPt R x y).c6 = R.zero) :
    x = zero6 R := by
  rcases hx with ⟨h0, h4a, h4b, h6⟩
  have ha : x.c2a = R.zero := by
    have h := hpair ⟨R.zero, R.zero, R.zero, R.one, R.zero, R.zero⟩ ⟨rfl, rfl, rfl, rfl⟩
    dsimp only [mulBlPt] at h
    simp only [R.mul_one, dom_mul_zero, R.add_zero, dom_zero_add] at h
    exact h
  have hb : x.c2b = R.zero := by
    have h := hpair ⟨R.zero, R.zero, R.zero, R.zero, R.one, R.zero⟩ ⟨rfl, rfl, rfl, rfl⟩
    dsimp only [mulBlPt] at h
    simp only [R.mul_one, dom_mul_zero, R.add_zero, dom_zero_add] at h
    exact h
  exact graded6_ext h0 ha hb h4a h4b h6

private lemma blLine_poincare (R : IntDomainS) (x : Graded6 R.R)
    (hx : IsDeg2 R x) (hpair : ∀ y, IsDeg4 R y → (mulBlLine R x y).c6 = R.zero) :
    x = zero6 R := by
  rcases hx with ⟨h0, h4a, h4b, h6⟩
  have ha : x.c2a = R.zero := by
    have h := hpair ⟨R.zero, R.zero, R.zero, R.one, R.zero, R.zero⟩ ⟨rfl, rfl, rfl, rfl⟩
    dsimp only [mulBlLine] at h
    simp only [R.mul_one, dom_mul_zero, dom_neg_zero, R.add_zero, dom_zero_add] at h
    exact h
  have hb : x.c2b = R.zero := by
    have h := hpair ⟨R.zero, R.zero, R.zero, R.zero, R.one, R.zero⟩ ⟨rfl, rfl, rfl, rfl⟩
    dsimp only [mulBlLine] at h
    simp only [R.mul_one, dom_mul_zero, R.add_zero, dom_zero_add] at h
    have hneg := congrArg R.neg h
    rw [dom_neg_neg, dom_neg_zero] at hneg
    exact hneg
  exact graded6_ext h0 ha hb h4a h4b h6

private theorem part3_ring_and_poincare (R : IntDomainS) :
    (∀ x y z, mulBlPt R (mulBlPt R x y) z = mulBlPt R x (mulBlPt R y z)) ∧
    (∀ x y, mulBlPt R x y = mulBlPt R y x) ∧
    (∀ x, mulBlPt R x (one6 R) = x) ∧
    (∀ x y z, mulBlPt R x (add6 R y z) = add6 R (mulBlPt R x y) (mulBlPt R x z)) ∧
    (∀ x y z, mulBlLine R (mulBlLine R x y) z = mulBlLine R x (mulBlLine R y z)) ∧
    (∀ x y, mulBlLine R x y = mulBlLine R y x) ∧
    (∀ x, mulBlLine R x (one6 R) = x) ∧
    (∀ x y z, mulBlLine R x (add6 R y z) = add6 R (mulBlLine R x y) (mulBlLine R x z)) ∧
    (∀ x, IsDeg2 R x → (∀ y, IsDeg4 R y → (mulBlPt R x y).c6 = R.zero) → x = zero6 R) ∧
    (∀ x, IsDeg2 R x → (∀ y, IsDeg4 R y → (mulBlLine R x y).c6 = R.zero) → x = zero6 R) :=
  ⟨blPt_mul_assoc R, blPt_mul_comm R, blPt_mul_one R, blPt_left_distrib R,
   blLine_mul_assoc R, blLine_mul_comm R, blLine_mul_one R, blLine_left_distrib R,
   blPt_poincare R, blLine_poincare R⟩

-- ============================================================================
-- Section 4: Exact Cubic Intersection Forms on H^2 (Part 4)
-- ============================================================================

private theorem part4_cubic_forms (R : IntDomainS) (a b : R.R) :
    (mulBlPt R (deg2 R a b) (mulBlPt R (deg2 R a b) (deg2 R a b))).c6 =
      R.add (cube R a) (cube R b) ∧
    (mulBlLine R (deg2 R a b) (mulBlLine R (deg2 R a b) (deg2 R a b))).c6 =
      R.mul (R.mul (R.add a b) (R.add a b)) (R.add a (R.neg (R.add b b))) := by
  have : Std.Associative R.add := ⟨R.add_assoc⟩
  have : Std.Commutative R.add := ⟨R.add_comm⟩
  have : Std.Associative R.mul := ⟨R.mul_assoc⟩
  have : Std.Commutative R.mul := ⟨R.mul_comm⟩
  constructor
  · dsimp only [mulBlPt, deg2, cube]
    simp only [dom_mul_zero, dom_zero_mul, R.add_zero, dom_zero_add]
  · dsimp only [mulBlLine, deg2]
    simp only [dom_mul_zero, dom_zero_mul, dom_neg_zero, R.add_zero, dom_zero_add,
      R.left_distrib, dom_right_distrib, dom_neg_add_distrib, dom_mul_neg]
    let a3 := R.mul a (R.mul a a)
    let a2b := R.mul a (R.mul a b)
    let ab2 := R.mul a (R.mul b b)
    let b3 := R.mul b (R.mul b b)
    have hcancel : ∀ x y : R.R, R.add (R.add x y) (R.neg y) = x := fun x y => by
      rw [R.add_assoc, R.add_neg, R.add_zero]
    have hneg_sum :
        R.add (R.add (R.neg a2b) (R.neg a2b)) (R.neg ab2) =
        R.neg (R.add (R.add a2b a2b) ab2) := by
      rw [dom_neg_add_distrib, dom_neg_add_distrib]
    have htarget :
        R.add (R.add (R.add a3 (R.neg ab2)) (R.add (R.neg ab2) (R.neg ab2)))
          (R.add (R.neg b3) (R.neg b3)) =
        R.add
          (R.add
            (R.add (R.add (R.add a3 (R.neg ab2)) (R.add (R.neg ab2) (R.neg ab2)))
              (R.add (R.neg b3) (R.neg b3)))
            (R.add (R.add a2b a2b) ab2))
          (R.add (R.add (R.neg a2b) (R.neg a2b)) (R.neg ab2)) := by
      rw [hneg_sum]
      exact (hcancel _ _).symm
    calc
      _ = R.add (R.add (R.add a3 (R.neg ab2)) (R.add (R.neg ab2) (R.neg ab2)))
            (R.add (R.neg b3) (R.neg b3)) := by dsimp only [a3, ab2, b3]; ac_rfl
      _ = R.add
            (R.add
              (R.add (R.add (R.add a3 (R.neg ab2)) (R.add (R.neg ab2) (R.neg ab2)))
                (R.add (R.neg b3) (R.neg b3)))
              (R.add (R.add a2b a2b) ab2))
            (R.add (R.add (R.neg a2b) (R.neg a2b)) (R.neg ab2)) := htarget
      _ = _ := by dsimp only [a3, a2b, ab2, b3]; ac_rfl

-- ============================================================================
-- Section 5: Non-Homeomorphism Obstruction & Concrete Z Witness (Parts 5 & 6)
-- ============================================================================

private theorem part5_non_iso (R : IntDomainS) :
    (∃ u, IsDeg2 R u ∧ u ≠ zero6 R ∧ mulBlLine R u u = zero6 R) ∧
    (∀ u, IsDeg2 R u → mulBlPt R u u = zero6 R → u = zero6 R) ∧
    IsEmpty (GradedCohomIso R) := by
  have hline : ∃ u, IsDeg2 R u ∧ u ≠ zero6 R ∧ mulBlLine R u u = zero6 R := by
    refine ⟨deg2 R R.one (R.neg R.one), ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
    · intro h
      have h1 := congrArg Graded6.c2a h
      exact R.one_ne_zero h1
    · apply graded6_ext <;> dsimp only [mulBlLine, deg2, zero6] <;>
        simp only [dom_mul_zero, R.mul_one, dom_mul_neg, dom_neg_neg, dom_neg_zero, R.add_zero, dom_zero_add]
      · exact R.add_neg R.one
      · have h1 : R.add (R.add (R.neg R.one) (R.neg R.one)) (R.add R.one R.one) = R.zero := by
          rw [R.add_assoc, ← R.add_assoc (R.neg R.one) R.one R.one, dom_neg_add,
            dom_zero_add, dom_neg_add]
        exact h1
  have hpt : ∀ u, IsDeg2 R u → mulBlPt R u u = zero6 R → u = zero6 R := by
    intro u hu hsq
    rcases hu with ⟨h0, h4a, h4b, h6⟩
    have ha2 : R.mul u.c2a u.c2a = R.zero := by
      have h := congrArg Graded6.c4a hsq
      dsimp only [mulBlPt, zero6] at h
      rw [h0, h4a] at h
      simp only [dom_mul_zero, R.add_zero, dom_zero_add] at h
      exact h
    have hb2 : R.mul u.c2b u.c2b = R.zero := by
      have h := congrArg Graded6.c4b hsq
      dsimp only [mulBlPt, zero6] at h
      rw [h0, h4b] at h
      simp only [dom_mul_zero, R.add_zero, dom_zero_add] at h
      exact h
    have ha : u.c2a = R.zero := (R.eq_zero_or_eq_zero u.c2a u.c2a ha2).elim id id
    have hb : u.c2b = R.zero := (R.eq_zero_or_eq_zero u.c2b u.c2b hb2).elim id id
    exact graded6_ext h0 ha hb h4a h4b h6
  refine ⟨hline, hpt, ?_⟩
  constructor
  intro iso
  rcases hline with ⟨u, hu2, hune, husq⟩
  let v := iso.invFun u
  have hv2 : IsDeg2 R v := iso.inv_deg2 u hu2
  have hvsq : mulBlPt R v v = zero6 R := by
    have h1 : iso.toFun (mulBlPt R v v) = zero6 R := by
      rw [iso.map_mul, iso.right_inv u, husq]
    have h2 := congrArg iso.invFun h1
    rw [iso.left_inv, ← iso.map_zero, iso.left_inv] at h2
    exact h2
  have hv0 : v = zero6 R := hpt v hv2 hvsq
  have hu0 : u = zero6 R := by
    have h := congrArg iso.toFun hv0
    rw [iso.right_inv u, iso.map_zero] at h
    exact h
  exact hune hu0

private def intDomain : IntDomainS where
  R := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  add_zero := Int.add_zero
  add_neg := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  mul_one := Int.mul_one
  left_distrib := Int.mul_add
  one_ne_zero := Int.one_ne_zero
  eq_zero_or_eq_zero := fun _ _ h => Int.mul_eq_zero.mp h

private theorem part6_concrete_witness : ∃ R : IntDomainS, IsEmpty (GradedCohomIso R) :=
  ⟨intDomain, (part5_non_iso intDomain).2.2⟩

end OMA.P_mo_426934

theorem OMA.solution : type_of% @OMA.S_mo_426934.main :=
  ⟨OMA.P_mo_426934.part1_betti_duality,
   OMA.P_mo_426934.part2_p3_betti,
   OMA.P_mo_426934.part3_ring_and_poincare,
   OMA.P_mo_426934.part4_cubic_forms,
   OMA.P_mo_426934.part5_non_iso,
   OMA.P_mo_426934.part6_concrete_witness⟩
