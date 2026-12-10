import OMAStatements.S_mo_468395

/-!
# Proof of `mo-468395` — Ribbon fusion categories for quantum $\mathfrak{sl}_2$ at odd roots of unity

Purely constructive proof (zero `Classical.choice`, axioms `[propext, Quot.sound]`) of
`OMA.S_mo_468395.main`.
-/

namespace OMA.P_mo_468395

open OMA.S_mo_468395

/-! ## Section 1: Elementary `CommDomain` and `domPow` arithmetic -/

private lemma add_right_neg (R : CommDomain) (a : R.Carrier) :
    R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private lemma add_sub_cancel (R : CommDomain) (a b : R.Carrier) :
    R.add (R.add a (R.neg b)) b = a := by
  rw [R.add_assoc, R.add_left_neg, R.add_zero]

private lemma sub_add_cancel (R : CommDomain) (a b : R.Carrier) :
    R.add (R.add a b) (R.neg b) = a := by
  rw [R.add_assoc, add_right_neg, R.add_zero]

private lemma neg_zero (R : CommDomain) : R.neg R.zero = R.zero := by
  have h := R.add_left_neg R.zero
  rw [R.add_zero] at h
  exact h

private lemma neg_neg (R : CommDomain) (a : R.Carrier) : R.neg (R.neg a) = a := by
  have h1 := R.add_left_neg (R.neg a)
  have h2 := congrArg (fun z => R.add z a) h1
  rw [R.add_assoc, R.add_left_neg, R.add_zero, R.zero_add] at h2
  exact h2

private lemma neg_add (R : CommDomain) (a b : R.Carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  have h1 : R.add (R.add (R.neg a) (R.neg b)) (R.add a b) = R.zero := by
    rw [R.add_assoc, ← R.add_assoc (R.neg b) a b, R.add_comm (R.neg b) a,
      R.add_assoc a (R.neg b) b, R.add_left_neg, R.add_zero, R.add_left_neg]
  have h2 := congrArg (fun z => R.add z (R.neg (R.add a b))) h1
  rw [sub_add_cancel, R.zero_add] at h2
  exact h2.symm

private lemma eq_of_sub_eq_zero (R : CommDomain) {a b : R.Carrier}
    (h : R.add a (R.neg b) = R.zero) : a = b := by
  have h2 := congrArg (fun z => R.add z b) h
  rw [add_sub_cancel, R.zero_add] at h2
  exact h2

private lemma right_distrib (R : CommDomain) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private lemma mul_zero (R : CommDomain) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h1 : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
    rw [← R.left_distrib, R.zero_add]
  have h2 := congrArg (fun z => R.add z (R.neg (R.mul a R.zero))) h1
  rw [sub_add_cancel, add_right_neg] at h2
  exact h2

private lemma zero_mul (R : CommDomain) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, mul_zero]

private lemma mul_neg (R : CommDomain) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  have h1 : R.add (R.mul a (R.neg b)) (R.mul a b) = R.zero := by
    rw [← R.left_distrib, R.add_left_neg, mul_zero]
  have h2 := congrArg (fun z => R.add z (R.neg (R.mul a b))) h1
  rw [sub_add_cancel, R.zero_add] at h2
  exact h2

private lemma neg_mul (R : CommDomain) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, mul_neg, R.mul_comm]

private lemma mul_left_cancel (R : CommDomain) {c a b : R.Carrier}
    (hc : c ≠ R.zero) (h : R.mul c a = R.mul c b) : a = b := by
  have h0 : R.mul c (R.add a (R.neg b)) = R.zero := by
    rw [R.left_distrib, mul_neg, h, add_right_neg]
  rcases R.mul_eq_zero h0 with hcz | hab
  · exact absurd hcz hc
  · exact eq_of_sub_eq_zero R hab

private lemma domPow_add (R : CommDomain) (x : R.Carrier) (m : Nat) :
    ∀ n : Nat, domPow R x (m + n) = R.mul (domPow R x m) (domPow R x n)
  | 0 => by
      change domPow R x m = R.mul (domPow R x m) R.one
      rw [R.mul_one]
  | n + 1 => by
      change R.mul (domPow R x (m + n)) x = R.mul (domPow R x m) (R.mul (domPow R x n) x)
      rw [domPow_add R x m n, R.mul_assoc]

private lemma domPow_mul (R : CommDomain) (x : R.Carrier) (m : Nat) :
    ∀ n : Nat, domPow R x (m * n) = domPow R (domPow R x m) n
  | 0 => rfl
  | n + 1 => by
      rw [Nat.mul_succ, domPow_add, domPow_mul R x m n]
      rfl

private lemma domPow_one_base (R : CommDomain) : ∀ n : Nat, domPow R R.one n = R.one
  | 0 => rfl
  | n + 1 => by
      change R.mul (domPow R R.one n) R.one = R.one
      rw [domPow_one_base R n, R.mul_one]

private lemma domPow_mul_base (R : CommDomain) (x y : R.Carrier) :
    ∀ n : Nat, domPow R (R.mul x y) n = R.mul (domPow R x n) (domPow R y n)
  | 0 => (R.one_mul R.one).symm
  | n + 1 => by
      change R.mul (domPow R (R.mul x y) n) (R.mul x y) =
        R.mul (R.mul (domPow R x n) x) (R.mul (domPow R y n) y)
      rw [domPow_mul_base R x y n]
      rw [R.mul_assoc, ← R.mul_assoc (domPow R y n) x y, R.mul_comm (domPow R y n) x,
        R.mul_assoc x (domPow R y n) y, ← R.mul_assoc]

private lemma domPow_mod (R : CommDomain) {N : Nat} {q : R.Carrier}
    (hN : domPow R q N = R.one) (m : Nat) :
    domPow R q (m % N) = domPow R q m := by
  have hdiv : N * (m / N) + m % N = m := Nat.div_add_mod m N
  rw [← hdiv, domPow_add, domPow_mul, hN, domPow_one_base, R.one_mul, hdiv]

private lemma domPow_eq_one_iff (R : CommDomain) {N : Nat} {q : R.Carrier}
    (hq : PrimRoot R N q) (m : Nat) :
    domPow R q m = R.one ↔ m % N = 0 := by
  rcases hq with ⟨hN1, hNpow, hmin⟩
  have hNpos : 0 < N := hN1
  rw [← domPow_mod R hNpow m]
  constructor
  · intro h
    cases h0 : m % N with
    | zero => rfl
    | succ r =>
        have hgt : 0 < m % N := by rw [h0]; exact Nat.succ_pos r
        have hlt : m % N < N := Nat.mod_lt m hNpos
        exact absurd h (hmin (m % N) hgt hlt)
  · intro h0
    rw [h0]
    rfl

private lemma mul_rootInv (R : CommDomain) {N : Nat} {q : R.Carrier}
    (hq : PrimRoot R N q) :
    R.mul q (rootInv R N q) = R.one := by
  rcases hq with ⟨hN1, hNpow, _⟩
  unfold rootInv
  rw [R.mul_comm]
  have h : (N - 1) + 1 = N := Nat.sub_add_cancel hN1
  change domPow R q ((N - 1) + 1) = R.one
  rw [h]
  exact hNpow

private lemma domPow_mul_rootInv (R : CommDomain) {N : Nat} {q : R.Carrier}
    (hq : PrimRoot R N q) (n : Nat) :
    R.mul (domPow R q n) (domPow R (rootInv R N q) n) = R.one := by
  rw [← domPow_mul_base, mul_rootInv R hq, domPow_one_base]

private lemma q_sub_qInv_ne_zero (R : CommDomain) {N : Nat} {q : R.Carrier}
    (hN : 3 ≤ N) (hq : PrimRoot R N q) :
    R.add q (R.neg (rootInv R N q)) ≠ R.zero := by
  intro h
  have heq : q = rootInv R N q := eq_of_sub_eq_zero R h
  have h2 : domPow R q 2 = R.one := by
    change R.mul (R.mul R.one q) q = R.one
    rw [R.one_mul]
    have hmul := mul_rootInv R hq
    rw [← heq] at hmul
    exact hmul
  exact hq.2.2 2 (by decide) (by omega) h2

/-! ## Section 2: Quantum integers and the transparency dichotomy -/

private lemma qInt_mul_diff (R : CommDomain) {N : Nat} {q : R.Carrier}
    (hq : PrimRoot R N q) :
    ∀ n : Nat,
      R.mul (R.add q (R.neg (rootInv R N q))) (qInt R N q n) =
        R.add (domPow R q n) (R.neg (domPow R (rootInv R N q) n))
  | 0 => by
      change R.mul _ R.zero = R.add R.one (R.neg R.one)
      rw [mul_zero, add_right_neg]
  | 1 => by
      change R.mul (R.add q (R.neg (rootInv R N q))) R.one =
        R.add (R.mul R.one q) (R.neg (R.mul R.one (rootInv R N q)))
      rw [R.mul_one, R.one_mul, R.one_mul]
  | n + 2 => by
      have ih1 := qInt_mul_diff R hq (n + 1)
      have ih0 := qInt_mul_diff R hq n
      change R.mul (R.add q (R.neg (rootInv R N q)))
          (R.add (R.mul (R.add q (rootInv R N q)) (qInt R N q (n + 1))) (R.neg (qInt R N q n))) =
        R.add (domPow R q (n + 2)) (R.neg (domPow R (rootInv R N q) (n + 2)))
      rw [R.left_distrib, mul_neg, ih0]
      rw [← R.mul_assoc, R.mul_comm (R.add q (R.neg (rootInv R N q))) (R.add q (rootInv R N q)),
        R.mul_assoc, ih1]
      rw [R.left_distrib, right_distrib, right_distrib, mul_neg, mul_neg]
      have hq1 : R.mul q (domPow R q (n + 1)) = domPow R q (n + 2) := by
        rw [R.mul_comm]; rfl
      have hqi1 : R.mul (rootInv R N q) (domPow R (rootInv R N q) (n + 1)) =
          domPow R (rootInv R N q) (n + 2) := by
        rw [R.mul_comm]; rfl
      have hcross1 : R.mul (rootInv R N q) (domPow R q (n + 1)) = domPow R q n := by
        change R.mul (rootInv R N q) (R.mul (domPow R q n) q) = domPow R q n
        rw [R.mul_comm (domPow R q n) q, ← R.mul_assoc, R.mul_comm (rootInv R N q) q,
          mul_rootInv R hq, R.one_mul]
      have hcross2 : R.mul q (domPow R (rootInv R N q) (n + 1)) =
          domPow R (rootInv R N q) n := by
        change R.mul q (R.mul (domPow R (rootInv R N q) n) (rootInv R N q)) =
          domPow R (rootInv R N q) n
        rw [R.mul_comm (domPow R (rootInv R N q) n) (rootInv R N q), ← R.mul_assoc,
          mul_rootInv R hq, R.one_mul]
      rw [hq1, hqi1, hcross1, hcross2, neg_add, neg_neg]
      have hcancel1 :
          R.add (R.add (domPow R q (n + 2)) (domPow R q n))
            (R.add (R.neg (domPow R (rootInv R N q) n)) (R.neg (domPow R (rootInv R N q) (n + 2)))) =
          R.add (R.add (domPow R q (n + 2)) (R.neg (domPow R (rootInv R N q) (n + 2))))
            (R.add (domPow R q n) (R.neg (domPow R (rootInv R N q) n))) := by
        rw [R.add_assoc (domPow R q (n + 2)), R.add_assoc (domPow R q (n + 2))]
        congr 1
        rw [← R.add_assoc (domPow R q n), R.add_comm (domPow R q n), R.add_assoc,
          R.add_comm (domPow R q n) (R.neg (domPow R (rootInv R N q) (n + 2))),
          ← R.add_assoc, R.add_comm (R.neg (domPow R (rootInv R N q) n))
            (R.neg (domPow R (rootInv R N q) (n + 2))),
          R.add_assoc, R.add_comm (R.neg (domPow R (rootInv R N q) n)) (domPow R q n)]
      rw [hcancel1, R.add_assoc]
      have hzero : R.add (R.add (domPow R q n) (R.neg (domPow R (rootInv R N q) n)))
          (R.add (R.neg (domPow R q n)) (domPow R (rootInv R N q) n)) = R.zero := by
        rw [R.add_assoc, ← R.add_assoc (R.neg (domPow R (rootInv R N q) n)),
          R.add_comm (R.neg (domPow R (rootInv R N q) n)) (R.neg (domPow R q n)),
          R.add_assoc (R.neg (domPow R q n)), R.add_left_neg, R.add_zero, add_right_neg]
      rw [hzero, R.add_zero]

private lemma qInt_double (R : CommDomain) {N : Nat} {q : R.Carrier}
    (hN : 3 ≤ N) (hq : PrimRoot R N q) (a : Nat) :
    qInt R N q (2 * a) =
      R.mul (R.add (domPow R q a) (domPow R (rootInv R N q) a)) (qInt R N q a) := by
  apply mul_left_cancel R (q_sub_qInv_ne_zero R hN hq)
  rw [qInt_mul_diff R hq (2 * a)]
  rw [← R.mul_assoc, R.mul_comm (R.add q (R.neg (rootInv R N q))), R.mul_assoc, qInt_mul_diff R hq a]
  rw [R.left_distrib, right_distrib, right_distrib, mul_neg, mul_neg]
  have h2a : 2 * a = a + a := Nat.two_mul a
  rw [h2a, domPow_add, domPow_add]
  have h1 : R.mul (domPow R (rootInv R N q) a) (domPow R q a) = R.one := by
    rw [R.mul_comm]; exact domPow_mul_rootInv R hq a
  have h2 : R.mul (domPow R q a) (domPow R (rootInv R N q) a) = R.one :=
    domPow_mul_rootInv R hq a
  rw [h1, h2]
  rw [R.add_assoc (R.mul (domPow R q a) (domPow R q a)),
    ← R.add_assoc R.one (R.neg R.one), add_right_neg, R.zero_add]

private lemma qInt_ne_zero_of_not_dvd (R : CommDomain) {N : Nat} {q : R.Carrier}
    (hq : PrimRoot R N q) {a : Nat} (hdvd : (2 * a) % N ≠ 0) :
    qInt R N q a ≠ R.zero := by
  intro h0
  have hdiff := qInt_mul_diff R hq a
  rw [h0, mul_zero] at hdiff
  have heq : domPow R q a = domPow R (rootInv R N q) a := eq_of_sub_eq_zero R hdiff.symm
  have h2a : domPow R q (2 * a) = R.one := by
    rw [Nat.two_mul, domPow_add]
    have hmul := domPow_mul_rootInv R hq a
    rw [← heq] at hmul
    exact hmul
  exact hdvd ((domPow_eq_one_iff R hq (2 * a)).mp h2a)

private lemma transparent_dichotomy (R : CommDomain) {N : Nat} {q : R.Carrier}
    (hN : 3 ≤ N) (hq : PrimRoot R N q) {j : Nat}
    (h1 : 1 + 1 < verlindeRank N) (hdvd : (2 * (j + 1)) % N ≠ 0)
    (ht : IsTransparent R N q j) :
    (j + 2) % N = 0 ∨ j % N = 0 := by
  have hstep := ht 1 h1
  unfold sMat qDim at hstep
  have hmul2 : (j + 1) * (1 + 1) = 2 * (j + 1) := Nat.mul_comm (j + 1) 2
  rw [hmul2, qInt_double R hN hq (j + 1)] at hstep
  have hq2 : qInt R N q (1 + 1) = R.add q (rootInv R N q) := by
    change R.add (R.mul (R.add q (rootInv R N q)) R.one) (R.neg R.zero) = R.add q (rootInv R N q)
    rw [R.mul_one, neg_zero, R.add_zero]
  rw [hq2, R.mul_comm (qInt R N q (j + 1))] at hstep
  have hnz : qInt R N q (j + 1) ≠ R.zero := qInt_ne_zero_of_not_dvd R hq hdvd
  rw [R.mul_comm (R.add (domPow R q (j + 1)) (domPow R (rootInv R N q) (j + 1))),
    R.mul_comm (R.add q (rootInv R N q))] at hstep
  have hsum : R.add (domPow R q (j + 1)) (domPow R (rootInv R N q) (j + 1)) =
      R.add q (rootInv R N q) := mul_left_cancel R hnz hstep
  have hfac : R.mul (R.add (domPow R q (j + 2)) (R.neg R.one))
      (R.add (domPow R q j) (R.neg R.one)) = R.zero := by
    have hmul := congrArg (fun z => R.mul (domPow R q (j + 1)) z) hsum
    rw [R.left_distrib, R.left_distrib, domPow_mul_rootInv R hq (j + 1)] at hmul
    have hq1 : R.mul (domPow R q (j + 1)) q = domPow R q (j + 2) := rfl
    have hqi : R.mul (domPow R q (j + 1)) (rootInv R N q) = domPow R q j := by
      change R.mul (R.mul (domPow R q j) q) (rootInv R N q) = domPow R q j
      rw [R.mul_assoc, mul_rootInv R hq, R.mul_one]
    rw [hq1, hqi] at hmul
    have h2 : R.mul (domPow R q (j + 1)) (domPow R q (j + 1)) =
        R.mul (domPow R q (j + 2)) (domPow R q j) := by
      rw [← domPow_add, ← domPow_add]
      congr 1
      omega
    rw [h2] at hmul
    rw [R.left_distrib, right_distrib, right_distrib, mul_neg, mul_neg, neg_mul, neg_mul,
      R.mul_one, R.one_mul, R.one_mul, neg_neg]
    have hsub := congrArg (fun z => R.add z (R.neg (R.add (domPow R q (j + 2)) (domPow R q j)))) hmul
    rw [add_right_neg, neg_add] at hsub
    have hrearr :
        R.add (R.add (R.mul (domPow R q (j + 2)) (domPow R q j)) (R.neg (domPow R q j)))
          (R.add (R.neg (domPow R q (j + 2))) R.one) =
        R.add (R.add (R.mul (domPow R q (j + 2)) (domPow R q j)) R.one)
          (R.add (R.neg (domPow R q (j + 2))) (R.neg (domPow R q j))) := by
      rw [R.add_assoc (R.mul (domPow R q (j + 2)) (domPow R q j)),
        R.add_assoc (R.mul (domPow R q (j + 2)) (domPow R q j))]
      congr 1
      rw [← R.add_assoc (R.neg (domPow R q j)), R.add_comm (R.neg (domPow R q j)),
        R.add_assoc (R.neg (domPow R q (j + 2))), R.add_comm (R.neg (domPow R q j)) R.one,
        ← R.add_assoc, R.add_comm (R.neg (domPow R q (j + 2))) R.one, R.add_assoc]
    rw [hrearr]
    exact hsub
  rcases R.mul_eq_zero hfac with h1' | h2'
  · exact Or.inl ((domPow_eq_one_iff R hq (j + 2)).mp (eq_of_sub_eq_zero R h1'))
  · exact Or.inr ((domPow_eq_one_iff R hq j).mp (eq_of_sub_eq_zero R h2'))

/-! ## Section 3: Odd `N ≥ 3` Müger center (`sVec`), non-modularity, and even `N = 2ℓ ≥ 6` (`Vec`) -/

private lemma transparent_zero (R : CommDomain) (N : Nat) (q : R.Carrier) :
    IsTransparent R N q 0 := by
  intro k _
  unfold sMat qDim
  change qInt R N q (1 * (k + 1)) = R.mul R.one (qInt R N q (k + 1))
  rw [Nat.one_mul, R.one_mul]

private lemma qInt_complement_neg (R : CommDomain) {N : Nat} {q : R.Carrier}
    (hN : 3 ≤ N) (hq : PrimRoot R N q) {a b : Nat} (hsum : (a + b) % N = 0) :
    qInt R N q a = R.neg (qInt R N q b) := by
  apply mul_left_cancel R (q_sub_qInv_ne_zero R hN hq)
  rw [qInt_mul_diff R hq a, mul_neg, qInt_mul_diff R hq b, neg_add, neg_neg]
  have h1 : domPow R q (a + b) = R.one := (domPow_eq_one_iff R hq (a + b)).mpr hsum
  rw [domPow_add] at h1
  have hqa : domPow R q a = domPow R (rootInv R N q) b := by
    have h2 := congrArg (fun z => R.mul z (domPow R (rootInv R N q) b)) h1
    rw [R.mul_assoc, domPow_mul_rootInv R hq b, R.mul_one, R.one_mul] at h2
    exact h2
  have hqia : domPow R (rootInv R N q) a = domPow R q b := by
    have h2 := congrArg (fun z => R.mul (domPow R (rootInv R N q) a) z) h1
    rw [← R.mul_assoc, R.mul_comm (domPow R (rootInv R N q) a), domPow_mul_rootInv R hq a,
      R.one_mul, R.mul_one] at h2
    exact h2.symm
  rw [hqa, hqia, R.add_comm]

private lemma finSum_pair_zero (R : CommDomain) (n : Nat) (f : Nat → R.Carrier)
    (hn : 2 ≤ n) (hf : ∀ j, j < n → j ≠ 0 → j ≠ n - 1 → f j = R.zero) :
    finSum R n f = R.add (f 0) (f (n - 1)) := by
  have hmid : ∀ m : Nat, 1 ≤ m → m ≤ n - 1 → finSum R m f = f 0 := by
    intro m hm1 hm2
    induction m with
    | zero => exact absurd hm1 (by decide)
    | succ m ih =>
        cases m with
        | zero =>
            change R.add R.zero (f 0) = f 0
            exact R.zero_add _
        | succ k =>
            change R.add (finSum R (k + 1) f) (f (k + 1)) = f 0
            rw [ih (Nat.succ_le_succ (Nat.zero_le k)) (Nat.le_of_succ_le hm2)]
            have h0 : f (k + 1) = R.zero := hf (k + 1) (by omega) (by omega) (by omega)
            rw [h0, R.add_zero]
  have hfin : finSum R n f = R.add (finSum R (n - 1) f) (f (n - 1)) := by
    cases n with
    | zero => exact absurd hn (by decide)
    | succ m => rfl
  rw [hfin, hmid (n - 1) (by omega) (Nat.le_refl _)]

private lemma odd_two_mul_mod_ne_zero {N j : Nat} (hodd : N % 2 = 1) (hj : j + 1 < N) :
    (2 * (j + 1)) % N ≠ 0 := by
  intro h0
  match Nat.lt_or_ge (2 * (j + 1)) N with
  | Or.inl hlt =>
      rw [Nat.mod_eq_of_lt hlt] at h0
      have hpos : 0 < 2 * (j + 1) := Nat.mul_pos (by decide) (Nat.succ_pos j)
      exact Nat.ne_of_gt hpos h0
  | Or.inr hge =>
      have hsub_lt : 2 * (j + 1) - N < N := Nat.sub_lt_left_of_lt_add hge (by
        rw [Nat.two_mul]
        exact Nat.add_lt_add hj hj)
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt] at h0
      have hle : 2 * (j + 1) ≤ N := Nat.le_of_sub_eq_zero h0
      have heq : N = 2 * (j + 1) := Nat.le_antisymm hge hle
      rw [heq, Nat.mul_mod_right] at hodd
      exact Nat.zero_ne_one hodd

private lemma odd_theorem (R : CommDomain) (N : Nat) (q : R.Carrier)
    (hN : 3 ≤ N) (hodd : N % 2 = 1) (hq : PrimRoot R N q) :
    (∀ j : Nat, j + 1 < N → (IsTransparent R N q j ↔ j = 0 ∨ j = N - 2)) ∧
    qDim R N q (N - 2) = R.neg R.one ∧
    oddTwist R N q 0 = R.one ∧
    oddTwist R N q (N - 2) = R.neg R.one ∧
    (∀ k : Nat, sMat R N q (N - 2) k = R.neg (sMat R N q 0 k)) ∧
    HasNonzeroSKernel R N q := by
  have hrank : verlindeRank N = N := by
    unfold verlindeRank
    rw [if_neg (by rw [hodd]; decide)]
  have hsrow : ∀ k : Nat, sMat R N q (N - 2) k = R.neg (sMat R N q 0 k) := by
    intro k
    unfold sMat
    apply qInt_complement_neg R hN hq
    have hsum : (N - 2 + 1) * (k + 1) + (0 + 1) * (k + 1) = N * (k + 1) := by
      rw [← Nat.add_mul]
      congr 1
      omega
    rw [hsum, Nat.mul_mod_right]
  have hdim : qDim R N q (N - 2) = R.neg R.one := by
    have h0 := hsrow 0
    unfold sMat at h0
    rw [Nat.mul_one, Nat.one_mul] at h0
    exact h0
  have htr_f : IsTransparent R N q (N - 2) := by
    intro k _
    rw [hsrow k, hdim, neg_mul, R.one_mul]
    unfold sMat qDim
    rw [Nat.one_mul]
  have htwist0 : oddTwist R N q 0 = R.one := by
    unfold oddTwist
    rw [if_pos rfl]
    simp only [Nat.zero_mul]
    rfl
  have htwistf : oddTwist R N q (N - 2) = R.neg R.one := by
    unfold oddTwist
    have hmod : (N - 2) % 2 = 1 := by
      have h1 : (N - 2) + 2 = N := Nat.sub_add_cancel (Nat.le_trans (by decide) hN)
      rw [← Nat.add_mod_right (N - 2) 2, h1, hodd]
    rw [if_neg (by rw [hmod]; decide)]
    have hdiv : ((N - 2) * ((N - 2) + 2) * ((N + 1) / 2)) % N = 0 := by
      have heq : (N - 2) * ((N - 2) + 2) * ((N + 1) / 2) =
          N * ((N - 2) * ((N + 1) / 2)) := by
        have h1 : (N - 2) + 2 = N := by omega
        rw [h1, Nat.mul_comm (N - 2) N, Nat.mul_assoc]
      rw [heq, Nat.mul_mod_right]
    rw [(domPow_eq_one_iff R hq _).mpr hdiv]
  have hker : HasNonzeroSKernel R N q := by
    refine ⟨fun j => if j = 0 ∨ j = N - 2 then R.one else R.zero, ?_, ?_⟩
    · refine ⟨0, by rw [hrank]; omega, ?_⟩
      dsimp only
      rw [if_pos (Or.inl rfl)]
      exact R.one_ne_zero
    · intro k _
      rw [hrank]
      rw [finSum_pair_zero R (N - 1) _ (by omega)]
      · dsimp only
        have h0 : (if (0 : Nat) = 0 ∨ (0 : Nat) = N - 2 then R.one else R.zero) = R.one :=
          if_pos (Or.inl rfl)
        have h1 : N - 1 - 1 = N - 2 := by omega
        rw [h1, h0, if_pos (Or.inr rfl), R.one_mul, R.one_mul, hsrow k, add_right_neg]
      · intro j hj1 hj2 hj3
        dsimp only
        have hne : ¬ (j = 0 ∨ j = N - 2) := fun h => h.elim hj2 (fun h' => hj3 h')
        rw [if_neg hne, zero_mul]
  refine ⟨?_, hdim, htwist0, htwistf, hsrow, hker⟩
  intro j hj
  constructor
  · intro ht
    have hdvd : (2 * (j + 1)) % N ≠ 0 := odd_two_mul_mod_ne_zero hodd hj
    rcases transparent_dichotomy R hN hq (by rw [hrank]; omega) hdvd ht with h1 | h2
    · right
      have hle : j + 2 ≤ N := by omega
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt] at h1
        omega
      · omega
    · left
      rw [Nat.mod_eq_of_lt (by omega)] at h2
      exact h2
  · rintro (rfl | rfl)
    · exact transparent_zero R N q
    · exact htr_f

private lemma even_muger_trivial (R : CommDomain) (ℓ : Nat) (q : R.Carrier)
    (hℓ : 3 ≤ ℓ) (hq : PrimRoot R (2 * ℓ) q) (j : Nat) (hj : j + 1 < ℓ) :
    IsTransparent R (2 * ℓ) q j ↔ j = 0 := by
  have hrank : verlindeRank (2 * ℓ) = ℓ := by
    unfold verlindeRank
    rw [if_pos (Nat.mul_mod_right 2 ℓ), Nat.mul_div_cancel_left ℓ (by decide)]
  constructor
  · intro ht
    have hdvd : (2 * (j + 1)) % (2 * ℓ) ≠ 0 := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rcases transparent_dichotomy R (by omega) hq (by rw [hrank]; omega) hdvd ht with h1 | h2
    · rw [Nat.mod_eq_of_lt (by omega)] at h1
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h2
      exact h2
  · rintro rfl
    exact transparent_zero R (2 * ℓ) q

private lemma odd_symmetry_and_reflection (R : CommDomain) (N : Nat) (q : R.Carrier)
    (hN : 3 ≤ N) (hodd : N % 2 = 1) (hq : PrimRoot R N q) :
    (∀ j k : Nat, sMat R N q j k = sMat R N q k j) ∧
    (∀ j : Nat, j + 1 < N → qDim R N q j ≠ R.zero) ∧
    (∀ j : Nat, j + 1 < N → qDim R N q (N - 2 - j) = R.neg (qDim R N q j)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j k
    unfold sMat
    rw [Nat.mul_comm]
  · intro j hj
    exact qInt_ne_zero_of_not_dvd R hq (odd_two_mul_mod_ne_zero hodd hj)
  · intro j hj
    unfold qDim
    apply qInt_complement_neg R hN hq
    have hsum : (N - 2 - j + 1) + (j + 1) = N := by omega
    rw [hsum, Nat.mod_self]

/-! ## Section 4: Concrete odd (`N = 3`) and even (`N = 6`) witnesses in `eisensteinDomain` -/

private lemma primRoot_omega : PrimRoot eisensteinDomain 3 omegaRoot := by
  refine ⟨by decide, rfl, ?_⟩
  intro m hm1 hm2
  match m with
  | 1 => decide
  | 2 => decide
  | 0 => exact absurd hm1 (by decide)
  | m + 3 => exact absurd hm2 (by omega)

private lemma primRoot_sixth : PrimRoot eisensteinDomain 6 sixthRoot := by
  refine ⟨by decide, rfl, ?_⟩
  intro m hm1 hm2
  match m with
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 0 => exact absurd hm1 (by decide)
  | m + 6 => exact absurd hm2 (by omega)

private lemma sixth_no_kernel : ¬ HasNonzeroSKernel eisensteinDomain 6 sixthRoot := by
  rintro ⟨c, ⟨j, hj, hcj⟩, hsum⟩
  have hrank : verlindeRank 6 = 3 := rfl
  rw [hrank] at hj hsum
  have hs00 : sMat eisensteinDomain 6 sixthRoot 0 0 = (1, 0) := rfl
  have hs01 : sMat eisensteinDomain 6 sixthRoot 0 1 = (1, 0) := rfl
  have hs10 : sMat eisensteinDomain 6 sixthRoot 1 0 = (1, 0) := rfl
  have hs11 : sMat eisensteinDomain 6 sixthRoot 1 1 = (-1, 0) := rfl
  have h0 := hsum 0 (by decide)
  have h1 := hsum 1 (by decide)
  change eisensteinDomain.add
      (eisensteinDomain.add (0, 0) (eisMul (c 0) (sMat eisensteinDomain 6 sixthRoot 0 0)))
      (eisMul (c 1) (sMat eisensteinDomain 6 sixthRoot 1 0)) = (0, 0) at h0
  change eisensteinDomain.add
      (eisensteinDomain.add (0, 0) (eisMul (c 0) (sMat eisensteinDomain 6 sixthRoot 0 1)))
      (eisMul (c 1) (sMat eisensteinDomain 6 sixthRoot 1 1)) = (0, 0) at h1
  rw [hs00, hs10] at h0
  rw [hs01, hs11] at h1
  have h0a : (0 + ((c 0).1 * 1 - (c 0).2 * 0)) + ((c 1).1 * 1 - (c 1).2 * 0) = 0 := congrArg Prod.fst h0
  have h0b : (0 + ((c 0).1 * 0 + (c 0).2 * 1 - (c 0).2 * 0)) +
      ((c 1).1 * 0 + (c 1).2 * 1 - (c 1).2 * 0) = 0 := congrArg Prod.snd h0
  have h1a : (0 + ((c 0).1 * 1 - (c 0).2 * 0)) + ((c 1).1 * (-1) - (c 1).2 * 0) = 0 := congrArg Prod.fst h1
  have h1b : (0 + ((c 0).1 * 0 + (c 0).2 * 1 - (c 0).2 * 0)) +
      ((c 1).1 * 0 + (c 1).2 * (-1) - (c 1).2 * 0) = 0 := congrArg Prod.snd h1
  have hc0 : c 0 = (0, 0) := Prod.ext (by omega) (by omega)
  have hc1 : c 1 = (0, 0) := Prod.ext (by omega) (by omega)
  match j with
  | 0 => exact hcj hc0
  | 1 => exact hcj hc1
  | j + 2 => exact absurd hj (by omega)

/-! ## Section 5: Final assembly -/

private theorem main_proved : type_of% @OMA.S_mo_468395.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact odd_theorem
  · exact even_muger_trivial
  · exact odd_symmetry_and_reflection
  · have h3 := odd_theorem eisensteinDomain 3 omegaRoot (by decide) rfl primRoot_omega
    exact ⟨primRoot_omega, (h3.1 1 (by decide)).mpr (Or.inr rfl), h3.2.2.2.1, h3.2.2.2.2.2⟩
  · refine ⟨primRoot_sixth, ?_, sixth_no_kernel⟩
    intro ht
    have h0 := (even_muger_trivial eisensteinDomain 3 sixthRoot (by decide) primRoot_sixth 1 (by decide)).mp ht
    exact absurd h0 (by decide)

end OMA.P_mo_468395

theorem OMA.solution : type_of% @OMA.S_mo_468395.main :=
  OMA.P_mo_468395.main_proved
