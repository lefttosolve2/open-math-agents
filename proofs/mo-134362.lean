import OMAStatements.S_mo_134362

namespace OMA.S_mo_134362

-- ============================================================================
-- Section 1: OrderedFieldS, ratCastF, ComplexK, sumFin, and Matrix Algebra
-- ============================================================================

private lemma f_add_zero (K : OrderedFieldS) (a : K.E) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private lemma f_add_right_neg (K : OrderedFieldS) (a : K.E) : K.add a (K.neg a) = K.zero := by
  rw [K.add_comm, K.add_left_neg]

private lemma f_right_distrib (K : OrderedFieldS) (a b c : K.E) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private lemma f_mul_one (K : OrderedFieldS) (a : K.E) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private lemma f_add_left_cancel (K : OrderedFieldS) {a b c : K.E} (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_left_neg, K.zero_add, K.zero_add] at h1
  exact h1

private lemma f_mul_zero (K : OrderedFieldS) (a : K.E) : K.mul a K.zero = K.zero := by
  apply f_add_left_cancel K (a := K.mul a K.zero)
  rw [← K.left_distrib, K.zero_add, f_add_zero]

private lemma f_zero_mul (K : OrderedFieldS) (a : K.E) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, f_mul_zero]

private lemma f_neg_unique (K : OrderedFieldS) {a b : K.E} (h : K.add a b = K.zero) : b = K.neg a := by
  apply f_add_left_cancel K (a := a)
  rw [h, f_add_right_neg]

private lemma f_neg_zero (K : OrderedFieldS) : K.neg K.zero = K.zero :=
  (f_neg_unique K (K.zero_add K.zero)).symm

private lemma f_neg_neg (K : OrderedFieldS) (a : K.E) : K.neg (K.neg a) = a :=
  (f_neg_unique K (K.add_left_neg a)).symm

private lemma f_neg_add (K : OrderedFieldS) (a b : K.E) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  symm; apply f_neg_unique K
  rw [K.add_assoc, ← K.add_assoc b, K.add_comm b (K.neg a), K.add_assoc,
      f_add_right_neg, f_add_zero, f_add_right_neg]

private lemma f_mul_neg (K : OrderedFieldS) (a b : K.E) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply f_neg_unique K
  rw [← K.left_distrib, f_add_right_neg, f_mul_zero]

private lemma f_neg_mul (K : OrderedFieldS) (a b : K.E) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, f_mul_neg, K.mul_comm]

private lemma f_inv_mul_cancel (K : OrderedFieldS) {a : K.E} (ha : a ≠ K.zero) :
    K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm, K.mul_inv_cancel a ha]

private lemma f_mul_ne_zero (K : OrderedFieldS) {a b : K.E} (ha : a ≠ K.zero) (hb : b ≠ K.zero) :
    K.mul a b ≠ K.zero := by
  intro h
  have h1 := congrArg (K.mul (K.inv a)) h
  rw [← K.mul_assoc, f_inv_mul_cancel K ha, K.one_mul, f_mul_zero] at h1
  exact hb h1

private lemma f_inv_mul (K : OrderedFieldS) {a b : K.E} (ha : a ≠ K.zero) (hb : b ≠ K.zero) :
    K.inv (K.mul a b) = K.mul (K.inv a) (K.inv b) := by
  have hab : K.mul a b ≠ K.zero := f_mul_ne_zero K ha hb
  have h1 : K.mul (K.mul a b) (K.mul (K.inv a) (K.inv b)) = K.one := by
    rw [K.mul_assoc, ← K.mul_assoc b, K.mul_comm b (K.inv a), K.mul_assoc (K.inv a),
        K.mul_inv_cancel b hb, f_mul_one, K.mul_inv_cancel a ha]
  have h2 := congrArg (K.mul (K.inv (K.mul a b))) h1
  rw [← K.mul_assoc, f_inv_mul_cancel K hab, K.one_mul, f_mul_one] at h2
  exact h2.symm

private lemma f_inv_one (K : OrderedFieldS) : K.inv K.one = K.one := by
  have h := K.mul_inv_cancel K.one K.one_ne_zero
  rw [K.one_mul] at h
  exact h

private lemma f_zero_lt_one (K : OrderedFieldS) : K.lt K.zero K.one := by
  rcases K.lt_trichotomy K.zero K.one with h | h | h
  · exact h
  · exact False.elim (K.one_ne_zero h.symm)
  · have hpos : K.lt K.zero (K.neg K.one) := by
      have h1 := K.add_lt_add_left K.one K.zero (K.neg K.one) h
      rw [K.add_left_neg, f_add_zero] at h1
      exact h1
    have hmul := K.mul_pos (K.neg K.one) (K.neg K.one) hpos hpos
    rw [f_neg_mul, f_mul_neg, f_neg_neg, K.one_mul] at hmul
    exact hmul

private lemma f_add_pos (K : OrderedFieldS) {a b : K.E} (ha : K.lt K.zero a) (hb : K.lt K.zero b) :
    K.lt K.zero (K.add a b) := by
  have h1 := K.add_lt_add_left K.zero b a hb
  rw [f_add_zero] at h1
  exact K.lt_trans K.zero a (K.add a b) ha h1

private lemma f_lt_ne (K : OrderedFieldS) {a b : K.E} (h : K.lt a b) : a ≠ b := by
  intro heq; subst heq; exact K.lt_irrefl a h

private lemma f_natCast_pos (K : OrderedFieldS) (n : Nat) (hn : 0 < n) :
    K.lt K.zero (natCastF K n) := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ m =>
    induction m with
    | zero => dsimp only [natCastF]; rw [K.zero_add]; exact f_zero_lt_one K
    | succ m ih =>
      dsimp only [natCastF]
      exact f_add_pos K (ih (Nat.zero_lt_succ m)) (f_zero_lt_one K)

private lemma f_natCast_ne_zero (K : OrderedFieldS) (n : Nat) (hn : n ≠ 0) :
    natCastF K n ≠ K.zero := by
  have hpos := f_natCast_pos K n (Nat.pos_of_ne_zero hn)
  exact Ne.symm (f_lt_ne K hpos)

private lemma f_natCast_add (K : OrderedFieldS) (m n : Nat) :
    natCastF K (m + n) = K.add (natCastF K m) (natCastF K n) := by
  induction n with
  | zero => dsimp only [natCastF]; rw [Nat.add_zero, f_add_zero]
  | succ n ih =>
    rw [Nat.add_succ]
    dsimp only [natCastF]
    rw [ih, K.add_assoc]

private lemma f_natCast_mul (K : OrderedFieldS) (m n : Nat) :
    natCastF K (m * n) = K.mul (natCastF K m) (natCastF K n) := by
  induction n with
  | zero => rw [Nat.mul_zero]; exact (f_mul_zero K _).symm
  | succ n ih =>
    rw [Nat.mul_succ]
    dsimp only [natCastF]
    rw [f_natCast_add, ih, K.left_distrib, f_mul_one]

private lemma f_intCast_ofNat (K : OrderedFieldS) (n : Nat) :
    intCastF K (n : Int) = natCastF K n := rfl

private lemma f_intCast_neg (K : OrderedFieldS) (a : Int) :
    intCastF K (-a) = K.neg (intCastF K a) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact (f_neg_zero K).symm
    | succ n => rfl
  | negSucc n =>
    dsimp only [intCastF]
    rw [Int.neg_negSucc, f_neg_neg]

private lemma f_intCast_add_nat (K : OrderedFieldS) (a : Int) (n : Nat) :
    intCastF K (a + (n : Int)) = K.add (intCastF K a) (natCastF K n) := by
  induction n with
  | zero =>
    change intCastF K (a + 0) = K.add (intCastF K a) K.zero
    rw [Int.add_zero, f_add_zero]
  | succ n ih =>
    have hstep : a + ((n + 1 : Nat) : Int) = (a + (n : Int)) + 1 := by omega
    rw [hstep]
    have h1 : ∀ x : Int, intCastF K (x + 1) = K.add (intCastF K x) K.one := by
      intro x
      cases x with
      | ofNat m => rfl
      | negSucc m =>
        cases m with
        | zero =>
          change K.zero = K.add (K.neg (natCastF K 1)) K.one
          dsimp only [natCastF]; rw [K.zero_add, K.add_left_neg]
        | succ m =>
          have heq : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
          rw [heq]
          change K.neg (natCastF K (m + 1)) = K.add (K.neg (K.add (natCastF K (m + 1)) K.one)) K.one
          rw [f_neg_add, K.add_assoc, K.add_left_neg, f_add_zero]
    rw [h1, ih]
    dsimp only [natCastF]
    rw [K.add_assoc]

private lemma f_intCast_add (K : OrderedFieldS) (a b : Int) :
    intCastF K (a + b) = K.add (intCastF K a) (intCastF K b) := by
  cases b with
  | ofNat n => exact f_intCast_add_nat K a n
  | negSucc n =>
    have h1 : a + Int.negSucc n = -((-a) + ((n + 1 : Nat) : Int)) := by omega
    rw [h1, f_intCast_neg, f_intCast_add_nat, f_intCast_neg, f_neg_add, f_neg_neg]
    rfl

private lemma f_intCast_mul (K : OrderedFieldS) (a b : Int) :
    intCastF K (a * b) = K.mul (intCastF K a) (intCastF K b) := by
  cases b with
  | ofNat n =>
    cases a with
    | ofNat m =>
      change natCastF K (m * n) = K.mul (natCastF K m) (natCastF K n)
      exact f_natCast_mul K m n
    | negSucc m =>
      have h1 : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        change -(Int.ofNat (m + 1)) * Int.ofNat n = -Int.ofNat ((m + 1) * n)
        rw [Int.neg_mul]; rfl
      rw [h1, f_intCast_neg]; change K.neg (natCastF K ((m + 1) * n)) = _; rw [f_natCast_mul]
      dsimp only [intCastF]
      rw [f_neg_mul]
  | negSucc n =>
    have h1 : a * Int.negSucc n = -(a * Int.ofNat (n + 1)) := by
      change a * (-(Int.ofNat (n + 1))) = -(a * Int.ofNat (n + 1))
      rw [Int.mul_neg]
    rw [h1, f_intCast_neg]
    have h2 : intCastF K (a * Int.ofNat (n + 1)) = K.mul (intCastF K a) (natCastF K (n + 1)) := by
      cases a with
      | ofNat m => exact f_natCast_mul K m (n + 1)
      | negSucc m =>
        have h3 : Int.negSucc m * Int.ofNat (n + 1) = -(Int.ofNat ((m + 1) * (n + 1))) := by
          change -(Int.ofNat (m + 1)) * Int.ofNat (n + 1) = -Int.ofNat ((m + 1) * (n + 1))
          rw [Int.neg_mul]; rfl
        rw [h3, f_intCast_neg]; change K.neg (natCastF K ((m + 1) * (n + 1))) = _; rw [f_natCast_mul]
        dsimp only [intCastF]
        rw [f_neg_mul]
    rw [h2]
    dsimp only [intCastF]
    rw [f_mul_neg]

private lemma ratCastF_normalize (K : OrderedFieldS) (num : Int) (den : Nat) (hnz : den ≠ 0) :
    ratCastF K (Rat.normalize num den hnz) = K.mul (intCastF K num) (K.inv (natCastF K den)) := by
  rw [Rat.normalize_eq hnz]
  dsimp only [ratCastF]
  let g := num.natAbs.gcd den
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right num.natAbs (Nat.pos_of_ne_zero hnz)
  have hg_ne : g ≠ 0 := Nat.ne_of_gt hg_pos
  have hg_dvd_den : g ∣ den := Nat.gcd_dvd_right num.natAbs den
  have hg_dvd_num : (g : Int) ∣ num := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left num.natAbs den)
  have hden_eq : (den / g) * g = den := Nat.div_mul_cancel hg_dvd_den
  have hnum_eq : (num / (g : Int)) * (g : Int) = num := Int.ediv_mul_cancel hg_dvd_num
  have hden_div_ne : den / g ≠ 0 := by
    intro h0; rw [h0, Nat.zero_mul] at hden_eq; exact hnz hden_eq.symm
  have hfg : natCastF K g ≠ K.zero := f_natCast_ne_zero K g hg_ne
  have hfd : natCastF K (den / g) ≠ K.zero := f_natCast_ne_zero K (den / g) hden_div_ne
  symm
  calc K.mul (intCastF K num) (K.inv (natCastF K den))
      = K.mul (intCastF K ((num / (g : Int)) * (g : Int))) (K.inv (natCastF K ((den / g) * g))) := by
          rw [hnum_eq, hden_eq]
    _ = K.mul (K.mul (intCastF K (num / (g : Int))) (natCastF K g))
          (K.mul (K.inv (natCastF K (den / g))) (K.inv (natCastF K g))) := by
          rw [f_intCast_mul, f_intCast_ofNat, f_natCast_mul, f_inv_mul K hfd hfg]
    _ = K.mul (intCastF K (num / (g : Int))) (K.inv (natCastF K (den / g))) := by
          rw [K.mul_assoc, ← K.mul_assoc (natCastF K g),
              K.mul_comm (natCastF K g) (K.inv (natCastF K (den / g))),
              K.mul_assoc (K.inv (natCastF K (den / g))),
              K.mul_inv_cancel (natCastF K g) hfg, f_mul_one]

private lemma ratCastF_zero (K : OrderedFieldS) : ratCastF K 0 = K.zero := by
  dsimp only [ratCastF]
  change K.mul K.zero (K.inv (natCastF K 1)) = K.zero
  exact f_zero_mul K _

private lemma ratCastF_one (K : OrderedFieldS) : ratCastF K 1 = K.one := by
  dsimp only [ratCastF]
  change K.mul (K.add K.zero K.one) (K.inv (K.add K.zero K.one)) = K.one
  rw [K.zero_add, f_inv_one, K.one_mul]

private lemma ratCastF_neg (K : OrderedFieldS) (q : Rat) :
    ratCastF K (-q) = K.neg (ratCastF K q) := by
  dsimp only [ratCastF]
  rw [Rat.neg_num, Rat.neg_den, f_intCast_neg, f_neg_mul]

private lemma ratCastF_add (K : OrderedFieldS) (a b : Rat) :
    ratCastF K (a + b) = K.add (ratCastF K a) (ratCastF K b) := by
  rw [Rat.add_def, ratCastF_normalize]
  have ha : natCastF K a.den ≠ K.zero := f_natCast_ne_zero K a.den a.den_nz
  have hb : natCastF K b.den ≠ K.zero := f_natCast_ne_zero K b.den b.den_nz
  rw [f_intCast_add, f_intCast_mul, f_intCast_mul, f_intCast_ofNat, f_intCast_ofNat,
      f_natCast_mul, f_inv_mul K ha hb, f_right_distrib]
  dsimp only [ratCastF]
  congr 1
  · rw [K.mul_assoc, ← K.mul_assoc (natCastF K b.den),
        K.mul_comm (natCastF K b.den) (K.inv (natCastF K a.den)),
        K.mul_assoc (K.inv (natCastF K a.den)), K.mul_inv_cancel (natCastF K b.den) hb, f_mul_one]
  · rw [K.mul_assoc, ← K.mul_assoc (natCastF K a.den),
        K.mul_inv_cancel (natCastF K a.den) ha, K.one_mul]

private lemma ratCastF_mul (K : OrderedFieldS) (a b : Rat) :
    ratCastF K (a * b) = K.mul (ratCastF K a) (ratCastF K b) := by
  rw [Rat.mul_def, ratCastF_normalize]
  have ha : natCastF K a.den ≠ K.zero := f_natCast_ne_zero K a.den a.den_nz
  have hb : natCastF K b.den ≠ K.zero := f_natCast_ne_zero K b.den b.den_nz
  rw [f_intCast_mul, f_natCast_mul, f_inv_mul K ha hb]
  dsimp only [ratCastF]
  rw [K.mul_assoc, ← K.mul_assoc (intCastF K b.num),
      K.mul_comm (intCastF K b.num) (K.inv (natCastF K a.den)),
      K.mul_assoc (K.inv (natCastF K a.den)), ← K.mul_assoc]

private lemma ratCastF_eq_zero_iff (K : OrderedFieldS) (q : Rat) :
    ratCastF K q = K.zero ↔ q = 0 := by
  constructor
  · intro h
    dsimp only [ratCastF] at h
    have hd : natCastF K q.den ≠ K.zero := f_natCast_ne_zero K q.den q.den_nz
    have h1 := congrArg (fun x => K.mul x (natCastF K q.den)) h
    rw [K.mul_assoc, f_inv_mul_cancel K hd, f_mul_one, f_zero_mul] at h1
    have hnum : q.num = 0 := by
      cases hn : q.num with
      | ofNat n =>
        cases n with
        | zero => rfl
        | succ n =>
          rw [hn] at h1
          exact False.elim (f_natCast_ne_zero K (n + 1) (Nat.succ_ne_zero n) h1)
      | negSucc n =>
        rw [hn] at h1
        dsimp only [intCastF] at h1
        have h2 := congrArg K.neg h1
        rw [f_neg_neg, f_neg_zero] at h2
        exact False.elim (f_natCast_ne_zero K (n + 1) (Nat.succ_ne_zero n) h2)
    have hden : q.den = 1 := by
      have hred := q.reduced
      rw [hnum] at hred
      simpa [Nat.Coprime] using hred
    exact Rat.ext hnum hden
  · intro h; subst h; exact ratCastF_zero K

-- ComplexK ring and conjugation lemmas
private lemma cExt (K : OrderedFieldS) {z w : ComplexK K} (hre : z.re = w.re) (him : z.im = w.im) :
    z = w := by
  cases z; cases w; congr

private lemma cAdd_assoc (K : OrderedFieldS) (a b c : ComplexK K) :
    cAdd K (cAdd K a b) c = cAdd K a (cAdd K b c) :=
  cExt K (K.add_assoc _ _ _) (K.add_assoc _ _ _)

private lemma cAdd_comm (K : OrderedFieldS) (a b : ComplexK K) :
    cAdd K a b = cAdd K b a :=
  cExt K (K.add_comm _ _) (K.add_comm _ _)

private lemma cZero_add (K : OrderedFieldS) (a : ComplexK K) :
    cAdd K (cZero K) a = a :=
  cExt K (K.zero_add _) (K.zero_add _)

private lemma cAdd_zero (K : OrderedFieldS) (a : ComplexK K) :
    cAdd K a (cZero K) = a :=
  cExt K (f_add_zero K _) (f_add_zero K _)

private lemma cAdd_left_neg (K : OrderedFieldS) (a : ComplexK K) :
    cAdd K (cNeg K a) a = cZero K :=
  cExt K (K.add_left_neg _) (K.add_left_neg _)

private lemma cMul_comm (K : OrderedFieldS) (a b : ComplexK K) :
    cMul K a b = cMul K b a := by
  apply cExt K
  · dsimp only [cMul]; rw [K.mul_comm a.re b.re, K.mul_comm a.im b.im]
  · dsimp only [cMul]; rw [K.mul_comm a.re b.im, K.mul_comm a.im b.re, K.add_comm]

private lemma f_add4_swap (K : OrderedFieldS) (x y z w : K.E) :
    K.add (K.add x y) (K.add z w) = K.add (K.add x z) (K.add w y) := by
  rw [K.add_assoc, ← K.add_assoc y z w, K.add_comm y z, K.add_assoc z y w,
      K.add_comm y w, ← K.add_assoc]

private lemma cMul_assoc (K : OrderedFieldS) (a b c : ComplexK K) :
    cMul K (cMul K a b) c = cMul K a (cMul K b c) := by
  apply cExt K <;> dsimp only [cMul]
  · rw [f_right_distrib, f_right_distrib, f_neg_mul, f_neg_add,
        K.left_distrib, K.left_distrib, f_mul_neg, f_neg_add]
    simp only [K.mul_assoc]
    exact f_add4_swap K _ _ _ _
  · rw [f_right_distrib, f_right_distrib, f_neg_mul,
        K.left_distrib, K.left_distrib, f_mul_neg]
    simp only [K.mul_assoc]
    rw [f_add4_swap K, K.add_comm (K.mul a.im (K.mul b.re c.re)) (K.neg (K.mul a.im (K.mul b.im c.im)))]

private lemma cOne_mul (K : OrderedFieldS) (a : ComplexK K) :
    cMul K (cOne K) a = a := by
  apply cExt K <;> dsimp only [cMul, cOne]
  · rw [K.one_mul, f_zero_mul, f_neg_zero, f_add_zero]
  · rw [K.one_mul, f_zero_mul, f_add_zero]

private lemma cMul_one (K : OrderedFieldS) (a : ComplexK K) :
    cMul K a (cOne K) = a := by
  rw [cMul_comm, cOne_mul]

private lemma cZero_mul (K : OrderedFieldS) (a : ComplexK K) :
    cMul K (cZero K) a = cZero K := by
  apply cExt K <;> dsimp only [cMul, cZero]
  · rw [f_zero_mul, f_zero_mul, f_neg_zero, K.zero_add]
  · rw [f_zero_mul, f_zero_mul, K.zero_add]

private lemma cMul_zero (K : OrderedFieldS) (a : ComplexK K) :
    cMul K a (cZero K) = cZero K := by
  rw [cMul_comm, cZero_mul]

private lemma cLeft_distrib (K : OrderedFieldS) (a b c : ComplexK K) :
    cMul K a (cAdd K b c) = cAdd K (cMul K a b) (cMul K a c) := by
  apply cExt K <;> dsimp only [cMul, cAdd]
  · rw [K.left_distrib, K.left_distrib, f_neg_add]
    rw [K.add_assoc, ← K.add_assoc (K.mul a.re c.re),
        K.add_comm (K.mul a.re c.re) (K.neg (K.mul a.im b.im)),
        K.add_assoc (K.neg (K.mul a.im b.im)), ← K.add_assoc]
  · rw [K.left_distrib, K.left_distrib]
    rw [K.add_assoc, ← K.add_assoc (K.mul a.re c.im),
        K.add_comm (K.mul a.re c.im) (K.mul a.im b.re),
        K.add_assoc (K.mul a.im b.re), ← K.add_assoc]

private lemma cRight_distrib (K : OrderedFieldS) (a b c : ComplexK K) :
    cMul K (cAdd K a b) c = cAdd K (cMul K a c) (cMul K b c) := by
  rw [cMul_comm, cLeft_distrib, cMul_comm K c a, cMul_comm K c b]

private lemma cConj_add (K : OrderedFieldS) (a b : ComplexK K) :
    cConj K (cAdd K a b) = cAdd K (cConj K a) (cConj K b) :=
  cExt K rfl (f_neg_add K _ _)

private lemma cConj_mul (K : OrderedFieldS) (a b : ComplexK K) :
    cConj K (cMul K a b) = cMul K (cConj K a) (cConj K b) := by
  apply cExt K <;> dsimp only [cConj, cMul]
  · rw [f_neg_mul, f_mul_neg, f_neg_neg]
  · rw [f_neg_add, f_mul_neg, f_neg_mul]

private lemma cConj_zero (K : OrderedFieldS) : cConj K (cZero K) = cZero K :=
  cExt K rfl (f_neg_zero K)

private lemma cConj_ofRat (K : OrderedFieldS) (q : Rat) :
    cConj K (cOfRat K q) = cOfRat K q :=
  cExt K rfl (f_neg_zero K)

private lemma cConj_conj (K : OrderedFieldS) (a : ComplexK K) :
    cConj K (cConj K a) = a :=
  cExt K rfl (f_neg_neg K _)

private lemma cOfRat_zero (K : OrderedFieldS) : cOfRat K 0 = cZero K :=
  cExt K (ratCastF_zero K) rfl

private lemma cOfRat_one (K : OrderedFieldS) : cOfRat K 1 = cOne K :=
  cExt K (ratCastF_one K) rfl

private lemma cOfRat_add (K : OrderedFieldS) (a b : Rat) :
    cOfRat K (a + b) = cAdd K (cOfRat K a) (cOfRat K b) := by
  apply cExt K
  · exact ratCastF_add K a b
  · exact (K.zero_add K.zero).symm

private lemma cOfRat_mul (K : OrderedFieldS) (a b : Rat) :
    cOfRat K (a * b) = cMul K (cOfRat K a) (cOfRat K b) := by
  apply cExt K <;> dsimp only [cOfRat, cMul]
  · rw [ratCastF_mul, f_zero_mul, f_neg_zero, f_add_zero]
  · rw [f_mul_zero, f_zero_mul, K.zero_add]

-- Generic sumFin lemmas
private lemma sumFin_congr {α : Type} {zero : α} {add : α → α → α} {n : Nat}
    {f g : Fin n → α} (h : ∀ i, f i = g i) :
    sumFin zero add n f = sumFin zero add n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [sumFin]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

private lemma sumFin_zero_all {α : Type} {zero : α} {add : α → α → α}
    (hadd0 : add zero zero = zero) {n : Nat} (f : Fin n → α) (hf : ∀ i, f i = zero) :
    sumFin zero add n f = zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => hf i.castSucc), hf (Fin.last n), hadd0]

private lemma sumFin_add_dist {α : Type} {zero : α} {add : α → α → α}
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hcomm : ∀ a b, add a b = add b a)
    (hzero : add zero zero = zero)
    {n : Nat} (f g : Fin n → α) :
    sumFin zero add n (fun i => add (f i) (g i)) =
    add (sumFin zero add n f) (sumFin zero add n g) := by
  induction n with
  | zero => exact hzero.symm
  | succ n ih =>
    dsimp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [hassoc, ← hassoc (sumFin zero add n (fun i => g i.castSucc)),
        hcomm (sumFin zero add n (fun i => g i.castSucc)) (f (Fin.last n)),
        hassoc (f (Fin.last n)), ← hassoc]

private lemma sumFin_single {α : Type} {zero : α} {add : α → α → α}
    (hzero_l : ∀ a, add zero a = a) (hzero_r : ∀ a, add a zero = a)
    {n : Nat} (i0 : Fin n) (f : Fin n → α) (h : ∀ i, i ≠ i0 → f i = zero) :
    sumFin zero add n f = f i0 := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ n ih =>
    dsimp only [sumFin]
    cases i0 using Fin.lastCases with
    | last =>
      rw [sumFin_zero_all (hzero_l zero) _ (fun i => h i.castSucc (fun heq => Nat.ne_of_lt i.isLt (congrArg Fin.val heq))), hzero_l]
    | cast j =>
      rw [h (Fin.last n) (fun heq => Nat.ne_of_lt j.isLt (congrArg Fin.val heq).symm), hzero_r]
      exact ih j (fun i => f i.castSucc) (fun i hne => h i.castSucc (fun heq => hne (Fin.ext (show i.val = j.val from congrArg (fun x : Fin (n + 1) => x.val) heq))))

private lemma sumFin_swap {α : Type} {zero : α} {add : α → α → α}
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hcomm : ∀ a b, add a b = add b a)
    (hzero_l : ∀ a, add zero a = a)
    {m n : Nat} (f : Fin m → Fin n → α) :
    sumFin zero add m (fun i => sumFin zero add n (fun j => f i j)) =
    sumFin zero add n (fun j => sumFin zero add m (fun i => f i j)) := by
  induction m with
  | zero =>
    dsimp only [sumFin]
    exact (sumFin_zero_all (hzero_l zero) _ (fun _ => rfl)).symm
  | succ m ih =>
    dsimp only [sumFin]
    rw [ih (fun i j => f i.castSucc j)]
    exact (sumFin_add_dist hassoc hcomm (hzero_l zero) _ _).symm

private lemma sumFin_map {α β : Type} {z1 : α} {a1 : α → α → α} {z2 : β} {a2 : β → β → β}
    (g : α → β) (hz : g z1 = z2) (ha : ∀ x y, g (a1 x y) = a2 (g x) (g y))
    {n : Nat} (f : Fin n → α) :
    g (sumFin z1 a1 n f) = sumFin z2 a2 n (fun i => g (f i)) := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    dsimp only [sumFin]
    rw [ha, ih (fun i => f i.castSucc)]

private lemma sumFin_nonneg (K : OrderedFieldS) {n : Nat} (f : Fin n → K.E)
    (hnn : ∀ i, K.lt K.zero (f i) ∨ f i = K.zero) :
    K.lt K.zero (sumFin K.zero K.add n f) ∨ sumFin K.zero K.add n f = K.zero := by
  induction n with
  | zero => right; rfl
  | succ m ihm =>
    dsimp only [sumFin]
    rcases ihm (fun i => f i.castSucc) (fun i => hnn i.castSucc) with h1 | h1
    · rcases hnn (Fin.last m) with h2 | h2
      · left; exact f_add_pos K h1 h2
      · left; rw [h2, f_add_zero]; exact h1
    · rw [h1, K.zero_add]; exact hnn (Fin.last m)

private lemma sumFin_pos_of_nonneg (K : OrderedFieldS) {n : Nat} (f : Fin n → K.E)
    (hnn : ∀ i, K.lt K.zero (f i) ∨ f i = K.zero)
    (hpos : ∃ i0, K.lt K.zero (f i0)) :
    K.lt K.zero (sumFin K.zero K.add n f) := by
  induction n with
  | zero => rcases hpos with ⟨i0, _⟩; exact Fin.elim0 i0
  | succ n ih =>
    dsimp only [sumFin]
    have hnn_init : ∀ i : Fin n, K.lt K.zero (f i.castSucc) ∨ f i.castSucc = K.zero :=
      fun i => hnn i.castSucc
    have hsum_nn := sumFin_nonneg K (fun i => f i.castSucc) hnn_init
    rcases hpos with ⟨i0, hi0⟩
    cases i0 using Fin.lastCases with
    | last =>
      rcases hsum_nn with h1 | h1
      · exact f_add_pos K h1 hi0
      · rw [h1, K.zero_add]; exact hi0
    | cast j =>
      have h1 := ih (fun i => f i.castSucc) hnn_init ⟨j, hi0⟩
      rcases hnn (Fin.last n) with h2 | h2
      · exact f_add_pos K h1 h2
      · rw [h2, f_add_zero]; exact h1

-- Matrix algebra over Rat
private lemma matQMul_assoc {m k l n : Nat} (A : MatQ m k) (B : MatQ k l) (C : MatQ l n) :
    matQMul (matQMul A B) C = matQMul A (matQMul B C) := by
  funext i j
  dsimp only [matQMul]
  refine Eq.trans (b := sumFin (0 : Rat) (· + ·) l (fun s =>
      sumFin (0 : Rat) (· + ·) k (fun r => A i r * B r s * C s j))) ?_ ?_
  · apply sumFin_congr; intro s
    exact sumFin_map (fun x => x * C s j) (Rat.zero_mul _) (fun x y => Rat.add_mul x y _) _
  · rw [sumFin_swap Rat.add_assoc Rat.add_comm Rat.zero_add]
    apply sumFin_congr; intro r
    rw [sumFin_map (fun x => A i r * x) (Rat.mul_zero _) (fun x y => Rat.mul_add _ x y) _]
    apply sumFin_congr; intro s
    exact Rat.mul_assoc _ _ _

private lemma matQMul_id_left {m n : Nat} (A : MatQ m n) : matQMul (matQId m) A = A := by
  funext i j
  dsimp only [matQMul, matQId]
  rw [sumFin_single Rat.zero_add Rat.add_zero i]
  · simp [Rat.one_mul]
  · intro r hr; simp [Ne.symm hr, Rat.zero_mul]

private lemma matQMul_id_right {m n : Nat} (A : MatQ m n) : matQMul A (matQId n) = A := by
  funext i j
  dsimp only [matQMul, matQId]
  rw [sumFin_single Rat.zero_add Rat.add_zero j]
  · simp [Rat.mul_one]
  · intro r hr; simp [hr, Rat.mul_zero]

private lemma matQMul_zero_left {m k n : Nat} (A : MatQ k n) :
    matQMul (matQZero m k) A = matQZero m n := by
  funext i j
  dsimp only [matQMul, matQZero]
  exact sumFin_zero_all (Rat.zero_add 0) _ (fun _ => Rat.zero_mul _)

private lemma matQMul_zero_right {m k n : Nat} (A : MatQ m k) :
    matQMul A (matQZero k n) = matQZero m n := by
  funext i j
  dsimp only [matQMul, matQZero]
  exact sumFin_zero_all (Rat.zero_add 0) _ (fun _ => Rat.mul_zero _)

private lemma matQVec_mul {m k n : Nat} (A : MatQ m k) (B : MatQ k n) (x : VecQ n) :
    matQVec (matQMul A B) x = matQVec A (matQVec B x) := by
  funext i
  dsimp only [matQVec, matQMul]
  refine Eq.trans (b := sumFin (0 : Rat) (· + ·) n (fun j =>
      sumFin (0 : Rat) (· + ·) k (fun r => A i r * B r j * x j))) ?_ ?_
  · apply sumFin_congr; intro j
    exact sumFin_map (fun t => t * x j) (Rat.zero_mul _) (fun a b => Rat.add_mul a b _) _
  · rw [sumFin_swap Rat.add_assoc Rat.add_comm Rat.zero_add]
    apply sumFin_congr; intro r
    rw [sumFin_map (fun t => A i r * t) (Rat.mul_zero _) (fun a b => Rat.mul_add _ a b) _]
    apply sumFin_congr; intro j
    exact Rat.mul_assoc _ _ _

private lemma matQVec_id {d : Nat} (x : VecQ d) : matQVec (matQId d) x = x := by
  funext i
  dsimp only [matQVec, matQId]
  rw [sumFin_single Rat.zero_add Rat.add_zero i]
  · simp [Rat.one_mul]
  · intro j hj; simp [Ne.symm hj, Rat.zero_mul]

private lemma matQVec_zero {m n : Nat} (A : MatQ m n) : matQVec A (vecQZero n) = vecQZero m := by
  funext i
  dsimp only [matQVec, vecQZero]
  exact sumFin_zero_all (Rat.zero_add 0) _ (fun _ => Rat.mul_zero _)

-- Matrix algebra over ComplexK
private lemma matQToC_id (K : OrderedFieldS) (d : Nat) :
    matQToC K (matQId d) = matCId K d := by
  funext i j
  dsimp only [matQToC, matQId, matCId]
  split
  · exact cOfRat_one K
  · exact cOfRat_zero K

private lemma matQToC_zero (K : OrderedFieldS) (m n : Nat) :
    matQToC K (matQZero m n) = matCZero K m n := by
  funext i j; exact cOfRat_zero K

private lemma matQToC_add (K : OrderedFieldS) {m n : Nat} (A B : MatQ m n) :
    matQToC K (matQAdd A B) = matCAdd K (matQToC K A) (matQToC K B) := by
  funext i j; exact cOfRat_add K _ _

private lemma matQToC_mul (K : OrderedFieldS) {m k n : Nat} (A : MatQ m k) (B : MatQ k n) :
    matQToC K (matQMul A B) = matCMul K (matQToC K A) (matQToC K B) := by
  funext i j
  dsimp only [matQToC, matQMul, matCMul]
  rw [sumFin_map (cOfRat K) (cOfRat_zero K) (cOfRat_add K)]
  apply sumFin_congr; intro r
  exact cOfRat_mul K _ _

private lemma matQToC_conj (K : OrderedFieldS) {m n : Nat} (A : MatQ m n) :
    matCConj K (matQToC K A) = matQToC K A := by
  funext i j; exact cConj_ofRat K _

private lemma matQToC_sumFin (K : OrderedFieldS) {m n l : Nat} (f : Fin l → MatQ m n) :
    matQToC K (sumFin (matQZero m n) matQAdd l f) =
    sumFin (matCZero K m n) (matCAdd K) l (fun r => matQToC K (f r)) :=
  sumFin_map (matQToC K) (matQToC_zero K m n) (matQToC_add K) f

private lemma matCMul_assoc (K : OrderedFieldS) {m k l n : Nat}
    (A : MatC K m k) (B : MatC K k l) (C : MatC K l n) :
    matCMul K (matCMul K A B) C = matCMul K A (matCMul K B C) := by
  funext i j
  dsimp only [matCMul]
  refine Eq.trans (b := sumFin (cZero K) (cAdd K) l (fun s =>
      sumFin (cZero K) (cAdd K) k (fun r => cMul K (cMul K (A i r) (B r s)) (C s j)))) ?_ ?_
  · apply sumFin_congr; intro s
    exact sumFin_map (fun x => cMul K x (C s j)) (cZero_mul K _) (fun x y => cRight_distrib K x y _) _
  · rw [sumFin_swap (cAdd_assoc K) (cAdd_comm K) (cZero_add K)]
    apply sumFin_congr; intro r
    rw [sumFin_map (fun x => cMul K (A i r) x) (cMul_zero K _) (fun x y => cLeft_distrib K _ x y) _]
    apply sumFin_congr; intro s
    exact cMul_assoc K _ _ _

private lemma matCMul_id_left (K : OrderedFieldS) {m n : Nat} (A : MatC K m n) :
    matCMul K (matCId K m) A = A := by
  funext i j
  dsimp only [matCMul, matCId]
  rw [sumFin_single (cZero_add K) (cAdd_zero K) i]
  · simp [cOne_mul]
  · intro r hr; simp [Ne.symm hr, cZero_mul]

private lemma matCMul_id_right (K : OrderedFieldS) {m n : Nat} (A : MatC K m n) :
    matCMul K A (matCId K n) = A := by
  funext i j
  dsimp only [matCMul, matCId]
  rw [sumFin_single (cZero_add K) (cAdd_zero K) j]
  · simp [cMul_one]
  · intro r hr; simp [hr, cMul_zero]

private lemma matCMul_zero_left (K : OrderedFieldS) {m k n : Nat} (A : MatC K k n) :
    matCMul K (matCZero K m k) A = matCZero K m n := by
  funext i j
  dsimp only [matCMul, matCZero]
  exact sumFin_zero_all (cZero_add K _) _ (fun _ => cZero_mul K _)

private lemma matCMul_zero_right (K : OrderedFieldS) {m k n : Nat} (A : MatC K m k) :
    matCMul K A (matCZero K k n) = matCZero K m n := by
  funext i j
  dsimp only [matCMul, matCZero]
  exact sumFin_zero_all (cZero_add K _) _ (fun _ => cMul_zero K _)

private lemma matCMul_add_left (K : OrderedFieldS) {m k n : Nat}
    (A B : MatC K m k) (C : MatC K k n) :
    matCMul K (matCAdd K A B) C = matCAdd K (matCMul K A C) (matCMul K B C) := by
  funext i j
  dsimp only [matCMul, matCAdd]
  rw [← sumFin_add_dist (cAdd_assoc K) (cAdd_comm K) (cZero_add K _)]
  apply sumFin_congr; intro r
  exact cRight_distrib K _ _ _

private lemma matCMul_add_right (K : OrderedFieldS) {m k n : Nat}
    (A : MatC K m k) (B C : MatC K k n) :
    matCMul K A (matCAdd K B C) = matCAdd K (matCMul K A B) (matCMul K A C) := by
  funext i j
  dsimp only [matCMul, matCAdd]
  rw [← sumFin_add_dist (cAdd_assoc K) (cAdd_comm K) (cZero_add K _)]
  apply sumFin_congr; intro r
  exact cLeft_distrib K _ _ _

private lemma matCVec_mul (K : OrderedFieldS) {m k n : Nat}
    (A : MatC K m k) (B : MatC K k n) (v : VecC K n) :
    matCVec K (matCMul K A B) v = matCVec K A (matCVec K B v) := by
  funext i
  dsimp only [matCVec, matCMul]
  refine Eq.trans (b := sumFin (cZero K) (cAdd K) n (fun j =>
      sumFin (cZero K) (cAdd K) k (fun r => cMul K (cMul K (A i r) (B r j)) (v j)))) ?_ ?_
  · apply sumFin_congr; intro j
    exact sumFin_map (fun t => cMul K t (v j)) (cZero_mul K _) (fun a b => cRight_distrib K a b _) _
  · rw [sumFin_swap (cAdd_assoc K) (cAdd_comm K) (cZero_add K)]
    apply sumFin_congr; intro r
    rw [sumFin_map (fun t => cMul K (A i r) t) (cMul_zero K _) (fun a b => cLeft_distrib K _ a b) _]
    apply sumFin_congr; intro j
    exact cMul_assoc K _ _ _

private lemma matCVec_id (K : OrderedFieldS) {d : Nat} (v : VecC K d) :
    matCVec K (matCId K d) v = v := by
  funext i
  dsimp only [matCVec, matCId]
  rw [sumFin_single (cZero_add K) (cAdd_zero K) i]
  · simp [cOne_mul]
  · intro j hj; simp [Ne.symm hj, cZero_mul]

private lemma matCVec_zero (K : OrderedFieldS) {m n : Nat} (A : MatC K m n) :
    matCVec K A (vecCZero K n) = vecCZero K m := by
  funext i
  dsimp only [matCVec, vecCZero]
  exact sumFin_zero_all (cZero_add K _) _ (fun _ => cMul_zero K _)

private lemma matCVec_add_mat (K : OrderedFieldS) {m n : Nat}
    (A B : MatC K m n) (v : VecC K n) :
    matCVec K (matCAdd K A B) v = fun i => cAdd K (matCVec K A v i) (matCVec K B v i) := by
  funext i
  dsimp only [matCVec, matCAdd]
  rw [← sumFin_add_dist (cAdd_assoc K) (cAdd_comm K) (cZero_add K _)]
  apply sumFin_congr; intro j
  exact cRight_distrib K _ _ _

private lemma matCVec_smul_mat (K : OrderedFieldS) {m n : Nat}
    (c : ComplexK K) (A : MatC K m n) (v : VecC K n) :
    matCVec K (matCSmul K c A) v = fun i => cMul K c (matCVec K A v i) := by
  funext i
  dsimp only [matCVec, matCSmul]
  rw [sumFin_map (cMul K c) (cMul_zero K c) (cLeft_distrib K c)]
  apply sumFin_congr; intro j
  exact cMul_assoc K _ _ _

private lemma matCVec_conj (K : OrderedFieldS) {m n : Nat} (A : MatC K m n) (v : VecC K n) :
    vecCConj K (matCVec K A v) = matCVec K (matCConj K A) (vecCConj K v) := by
  funext i
  dsimp only [vecCConj, matCVec, matCConj]
  rw [sumFin_map (cConj K) (cConj_zero K) (cConj_add K)]
  apply sumFin_congr; intro j
  exact cConj_mul K _ _

private lemma matCVec_sumFin_mat (K : OrderedFieldS) {m n l : Nat}
    (f : Fin l → MatC K m n) (v : VecC K n) (i : Fin m) :
    matCVec K (sumFin (matCZero K m n) (matCAdd K) l f) v i =
    sumFin (cZero K) (cAdd K) l (fun r => matCVec K (f r) v i) := by
  induction l with
  | zero =>
    dsimp only [sumFin, matCVec, matCZero]
    exact sumFin_zero_all (cZero_add K _) _ (fun _ => cZero_mul K _)
  | succ l ih =>
    dsimp only [sumFin]
    rw [matCVec_add_mat]
    exact congrArg (fun x => cAdd K x _) (ih (fun r => f r.castSucc))

private lemma bilinearC_zero_left (K : OrderedFieldS) {d : Nat} (Q : MatC K d d) (v : VecC K d) :
    bilinearC K Q (vecCZero K d) v = cZero K := by
  dsimp only [bilinearC, vecCZero]
  exact sumFin_zero_all (cZero_add K _) _ (fun _ => cZero_mul K _)

private lemma bilinearC_zero_right (K : OrderedFieldS) {d : Nat} (Q : MatC K d d) (u : VecC K d) :
    bilinearC K Q u (vecCZero K d) = cZero K := by
  dsimp only [bilinearC, vecCZero]
  apply sumFin_zero_all (cZero_add K _)
  intro i
  rw [sumFin_zero_all (cZero_add K _) _ (fun _ => cMul_zero K _), cMul_zero]

private lemma bilinearC_add_mat (K : OrderedFieldS) {d : Nat}
    (Q1 Q2 : MatC K d d) (u v : VecC K d) :
    bilinearC K (matCAdd K Q1 Q2) u v =
    cAdd K (bilinearC K Q1 u v) (bilinearC K Q2 u v) := by
  dsimp only [bilinearC, matCAdd]
  rw [← sumFin_add_dist (cAdd_assoc K) (cAdd_comm K) (cZero_add K _)]
  apply sumFin_congr; intro i
  rw [← cLeft_distrib, ← sumFin_add_dist (cAdd_assoc K) (cAdd_comm K) (cZero_add K _)]
  congr 1; apply sumFin_congr; intro j
  exact cRight_distrib K _ _ _

private lemma bilinearC_sumFin_mat (K : OrderedFieldS) {d l : Nat}
    (Qs : Fin l → MatC K d d) (u v : VecC K d) :
    bilinearC K (sumFin (matCZero K d d) (matCAdd K) l Qs) u v =
    sumFin (cZero K) (cAdd K) l (fun r => bilinearC K (Qs r) u v) := by
  induction l with
  | zero =>
    dsimp only [sumFin, bilinearC, matCZero]
    apply sumFin_zero_all (cZero_add K _)
    intro i
    rw [sumFin_zero_all (cZero_add K _) _ (fun _ => cZero_mul K _), cMul_zero]
  | succ l ih =>
    dsimp only [sumFin]
    rw [bilinearC_add_mat, ih (fun r => Qs r.castSucc)]

private lemma bilinearC_add_left (K : OrderedFieldS) {d : Nat}
    (Q : MatC K d d) (u1 u2 v : VecC K d) :
    bilinearC K Q (fun i => cAdd K (u1 i) (u2 i)) v =
    cAdd K (bilinearC K Q u1 v) (bilinearC K Q u2 v) := by
  dsimp only [bilinearC]
  rw [← sumFin_add_dist (cAdd_assoc K) (cAdd_comm K) (cZero_add K _)]
  apply sumFin_congr; intro i
  exact cRight_distrib K _ _ _

private lemma bilinearC_add_right (K : OrderedFieldS) {d : Nat}
    (Q : MatC K d d) (u v1 v2 : VecC K d) :
    bilinearC K Q u (fun i => cAdd K (v1 i) (v2 i)) =
    cAdd K (bilinearC K Q u v1) (bilinearC K Q u v2) := by
  dsimp only [bilinearC]
  rw [← sumFin_add_dist (cAdd_assoc K) (cAdd_comm K) (cZero_add K _)]
  apply sumFin_congr; intro i
  rw [← cLeft_distrib, ← sumFin_add_dist (cAdd_assoc K) (cAdd_comm K) (cZero_add K _)]
  congr 1; apply sumFin_congr; intro j
  exact cLeft_distrib K _ _ _

private lemma bilinearC_smul_left (K : OrderedFieldS) {d : Nat}
    (Q : MatC K d d) (c : ComplexK K) (u v : VecC K d) :
    bilinearC K Q (fun i => cMul K c (u i)) v = cMul K c (bilinearC K Q u v) := by
  dsimp only [bilinearC]
  rw [sumFin_map (cMul K c) (cMul_zero K c) (cLeft_distrib K c)]
  apply sumFin_congr; intro i
  exact cMul_assoc K _ _ _

private lemma bilinearC_sumFin_left (K : OrderedFieldS) {d l : Nat}
    (Q : MatC K d d) (us : Fin l → VecC K d) (v : VecC K d) :
    bilinearC K Q (fun i => sumFin (cZero K) (cAdd K) l (fun r => us r i)) v =
    sumFin (cZero K) (cAdd K) l (fun r => bilinearC K Q (us r) v) := by
  induction l with
  | zero => exact bilinearC_zero_left K Q v
  | succ l ih =>
    dsimp only [sumFin]
    rw [bilinearC_add_left, ih (fun r => us r.castSucc)]

private lemma bilinearC_sumFin_right (K : OrderedFieldS) {d l : Nat}
    (Q : MatC K d d) (u : VecC K d) (vs : Fin l → VecC K d) :
    bilinearC K Q u (fun i => sumFin (cZero K) (cAdd K) l (fun r => vs r i)) =
    sumFin (cZero K) (cAdd K) l (fun r => bilinearC K Q u (vs r)) := by
  induction l with
  | zero => exact bilinearC_zero_right K Q u
  | succ l ih =>
    dsimp only [sumFin]
    rw [bilinearC_add_right, ih (fun r => vs r.castSucc)]

private lemma bilinearC_pullback (K : OrderedFieldS) {d k : Nat}
    (Q : MatQ d d) (A : MatQ d k) (u v : VecC K k) :
    bilinearC K (matQToC K (matQMul (matQTranspose A) (matQMul Q A))) u v =
    bilinearC K (matQToC K Q) (matCVec K (matQToC K A) u) (matCVec K (matQToC K A) v) := by
  rw [matQToC_mul, matQToC_mul]
  dsimp only [bilinearC, matCVec, matCMul, matQToC, matQTranspose]
  -- Left side: sum_a u_a * sum_b (sum_i A_i_a * (sum_j Q_i_j * A_j_b)) * v_b
  -- Right side: sum_i (sum_a A_i_a * u_a) * sum_j Q_i_j * (sum_b A_j_b * v_b)
  have hL : ∀ a : Fin k,
      cMul K (u a) (sumFin (cZero K) (cAdd K) k (fun b =>
        cMul K (sumFin (cZero K) (cAdd K) d (fun i =>
          cMul K (cOfRat K (A i a)) (sumFin (cZero K) (cAdd K) d (fun j =>
            cMul K (cOfRat K (Q i j)) (cOfRat K (A j b)))))) (v b))) =
      sumFin (cZero K) (cAdd K) d (fun i =>
        cMul K (cMul K (cOfRat K (A i a)) (u a))
          (sumFin (cZero K) (cAdd K) d (fun j =>
            cMul K (cOfRat K (Q i j))
              (sumFin (cZero K) (cAdd K) k (fun b => cMul K (cOfRat K (A j b)) (v b)))))) := by
    intro a
    rw [sumFin_map (cMul K (u a)) (cMul_zero K _) (cLeft_distrib K _)]
    refine Eq.trans (b := sumFin (cZero K) (cAdd K) k (fun b =>
        sumFin (cZero K) (cAdd K) d (fun i =>
          cMul K (cMul K (cOfRat K (A i a)) (u a))
            (sumFin (cZero K) (cAdd K) d (fun j =>
              cMul K (cOfRat K (Q i j)) (cMul K (cOfRat K (A j b)) (v b))))))) ?_ ?_
    · apply sumFin_congr; intro b
      rw [sumFin_map (fun x => cMul K x (v b)) (cZero_mul K _) (fun x y => cRight_distrib K x y _)]
      rw [sumFin_map (cMul K (u a)) (cMul_zero K _) (cLeft_distrib K _)]
      apply sumFin_congr; intro i
      rw [← cMul_assoc, ← cMul_assoc, cMul_comm K (u a) (cOfRat K (A i a)), cMul_assoc]
      congr 1
      rw [sumFin_map (fun x => cMul K x (v b)) (cZero_mul K _) (fun x y => cRight_distrib K x y _)]
      apply sumFin_congr; intro j
      exact cMul_assoc K _ _ _
    · rw [sumFin_swap (cAdd_assoc K) (cAdd_comm K) (cZero_add K)]
      apply sumFin_congr; intro i
      rw [← sumFin_map (cMul K (cMul K (cOfRat K (A i a)) (u a))) (cMul_zero K _) (cLeft_distrib K _)]
      congr 1
      rw [sumFin_swap (cAdd_assoc K) (cAdd_comm K) (cZero_add K)]
      apply sumFin_congr; intro j
      exact (sumFin_map (cMul K (cOfRat K (Q i j))) (cMul_zero K _) (cLeft_distrib K _) _).symm
  rw [sumFin_congr hL]
  rw [sumFin_swap (cAdd_assoc K) (cAdd_comm K) (cZero_add K)]
  apply sumFin_congr; intro i
  exact (sumFin_map (fun x => cMul K x (sumFin (cZero K) (cAdd K) d (fun j =>
    cMul K (cOfRat K (Q i j)) (sumFin (cZero K) (cAdd K) k (fun b => cMul K (cOfRat K (A j b)) (v b))))))
    (cZero_mul K _) (fun x y => cRight_distrib K x y _) _).symm

-- ============================================================================
-- Section 2: Constructive Gaussian Elimination over Rat
-- ============================================================================

private def swapRowQ {d : Nat} (r1 r2 : Fin d) : MatQ d d :=
  fun i j =>
    if i = r1 then (if j = r2 then 1 else 0)
    else if i = r2 then (if j = r1 then 1 else 0)
    else if i = j then 1 else 0

private lemma swapRowQ_invol {d : Nat} (r1 r2 : Fin d) :
    matQMul (swapRowQ r1 r2) (swapRowQ r1 r2) = matQId d := by
  funext i j
  dsimp only [matQMul, swapRowQ, matQId]
  by_cases h1 : i = r1
  · subst h1
    rw [sumFin_single Rat.zero_add Rat.add_zero r2]
    · by_cases h12 : r2 = i
      · subst h12; simp [Rat.one_mul, eq_comm]
      · simp [h12, eq_comm, Rat.one_mul]
    · intro k hk; simp [hk, Rat.zero_mul]
  · by_cases h2 : i = r2
    · subst h2
      rw [sumFin_single Rat.zero_add Rat.add_zero r1]
      · simp [h1, eq_comm, Rat.one_mul]
      · intro k hk; simp [h1, hk, Rat.zero_mul]
    · rw [sumFin_single Rat.zero_add Rat.add_zero i]
      · simp [h1, h2, Rat.one_mul]
      · intro k hk; simp [h1, h2, Ne.symm hk, Rat.zero_mul]

private def scaleRowQ {d : Nat} (r : Fin d) (c : Rat) : MatQ d d :=
  fun i j => if i = j then (if i = r then c else 1) else 0

private lemma scaleRowQ_inv {d : Nat} (r : Fin d) (c : Rat) (hc : c ≠ 0) :
    matQMul (scaleRowQ r c) (scaleRowQ r c⁻¹) = matQId d ∧
    matQMul (scaleRowQ r c⁻¹) (scaleRowQ r c) = matQId d := by
  constructor <;> (
    funext i j
    dsimp only [matQMul, scaleRowQ, matQId]
    rw [sumFin_single Rat.zero_add Rat.add_zero i]
    · by_cases hij : i = j
      · subst hij
        by_cases hir : i = r
        · subst hir; simp [Rat.mul_inv_cancel c hc, Rat.mul_comm c⁻¹ c]
        · simp [hir]
      · simp [hij, Rat.mul_zero]
    · intro k hk; simp [Ne.symm hk, Rat.zero_mul])

private def addRowMulQ {d : Nat} (dst src : Fin d) (c : Rat) : MatQ d d :=
  fun i j => (if i = j then 1 else 0) + (if i = dst ∧ j = src then c else 0)

private lemma addRowMulQ_inv {d : Nat} (dst src : Fin d) (hne : dst ≠ src) (c : Rat) :
    matQMul (addRowMulQ dst src c) (addRowMulQ dst src (-c)) = matQId d ∧
    matQMul (addRowMulQ dst src (-c)) (addRowMulQ dst src c) = matQId d := by
  have hgen : ∀ x : Rat, matQMul (addRowMulQ dst src x) (addRowMulQ dst src (-x)) = matQId d := by
    intro x
    funext i j
    dsimp only [matQMul, addRowMulQ, matQId]
    by_cases hid : i = dst
    · subst hid
      have hterm : ∀ k : Fin d,
          ((if i = k then (1 : Rat) else 0) + (if i = i ∧ k = src then x else 0)) *
          ((if k = j then (1 : Rat) else 0) + (if k = i ∧ j = src then -x else 0)) =
          (if k = i then (if i = j then (1 : Rat) else 0) + (if j = src then -x else 0) else 0) +
          (if k = src then x * (if src = j then (1 : Rat) else 0) else 0) := by
        intro k
        by_cases hki : k = i
        · subst hki; simp [hne, Rat.add_zero, Rat.one_mul]
        · by_cases hks : k = src
          · subst hks; simp [hne, Ne.symm hne, Rat.zero_add, Rat.add_zero]
          · simp [hki, Ne.symm hki, hks, Rat.zero_add, Rat.zero_mul]
      rw [sumFin_congr hterm, sumFin_add_dist Rat.add_assoc Rat.add_comm (Rat.zero_add 0)]
      rw [sumFin_single Rat.zero_add Rat.add_zero i _ (fun k hk => by simp [hk])]
      rw [sumFin_single Rat.zero_add Rat.add_zero src _ (fun k hk => by simp [hk])]
      simp only [↓reduceIte]
      by_cases hjs : j = src
      · subst hjs; simp [hne, Rat.zero_add, Rat.mul_one, Rat.neg_add_cancel]
      · simp [hjs, Ne.symm hjs, Rat.add_zero, Rat.mul_zero]
    · rw [sumFin_single Rat.zero_add Rat.add_zero i]
      · simp [hid, Rat.add_zero, Rat.one_mul]
      · intro k hk; simp [hid, Ne.symm hk, Rat.zero_add, Rat.zero_mul]
  exact ⟨hgen c, by simpa [Rat.neg_neg] using hgen (-c)⟩

-- Elementary invertible matrix bundle: E * Einv = I and Einv * E = I
private structure InvMatQ (d : Nat) where
  E : MatQ d d
  Einv : MatQ d d
  left_inv : matQMul Einv E = matQId d
  right_inv : matQMul E Einv = matQId d

private def invMatQ_id (d : Nat) : InvMatQ d :=
  ⟨matQId d, matQId d, matQMul_id_left _, matQMul_id_left _⟩

private def invMatQ_comp {d : Nat} (M1 M2 : InvMatQ d) : InvMatQ d where
  E := matQMul M1.E M2.E
  Einv := matQMul M2.Einv M1.Einv
  left_inv := by rw [matQMul_assoc, ← matQMul_assoc M1.Einv, M1.left_inv, matQMul_id_left, M2.left_inv]
  right_inv := by rw [matQMul_assoc, ← matQMul_assoc M2.E, M2.right_inv, matQMul_id_left, M1.right_inv]

private def invMatQ_swap {d : Nat} (r1 r2 : Fin d) : InvMatQ d :=
  ⟨swapRowQ r1 r2, swapRowQ r1 r2, swapRowQ_invol r1 r2, swapRowQ_invol r1 r2⟩

private def invMatQ_scale {d : Nat} (r : Fin d) (c : Rat) (hc : c ≠ 0) : InvMatQ d :=
  ⟨scaleRowQ r c, scaleRowQ r c⁻¹, (scaleRowQ_inv r c hc).2, (scaleRowQ_inv r c hc).1⟩

private def invMatQ_addMul {d : Nat} (dst src : Fin d) (hne : dst ≠ src) (c : Rat) : InvMatQ d :=
  ⟨addRowMulQ dst src c, addRowMulQ dst src (-c), (addRowMulQ_inv dst src hne c).2, (addRowMulQ_inv dst src hne c).1⟩

-- Helper: entry formulas after left-multiplying A by elementary matrices
private lemma swapRowQ_mul_apply {d k : Nat} (r1 r2 : Fin d) (A : MatQ d k) (i : Fin d) (j : Fin k) :
    matQMul (swapRowQ r1 r2) A i j =
    if i = r1 then A r2 j else if i = r2 then A r1 j else A i j := by
  dsimp only [matQMul, swapRowQ]
  by_cases h1 : i = r1
  · subst h1; simp only [↓reduceIte]
    rw [sumFin_single Rat.zero_add Rat.add_zero r2]
    · simp [Rat.one_mul]
    · intro l hl; simp [hl, Rat.zero_mul]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i = r2
    · subst h2; simp only [↓reduceIte]
      rw [sumFin_single Rat.zero_add Rat.add_zero r1]
      · simp [Rat.one_mul]
      · intro l hl; simp [hl, Rat.zero_mul]
    · simp only [h2, ↓reduceIte]
      rw [sumFin_single Rat.zero_add Rat.add_zero i]
      · simp [Rat.one_mul]
      · intro l hl; simp [Ne.symm hl, Rat.zero_mul]

private lemma scaleRowQ_mul_apply {d k : Nat} (r : Fin d) (c : Rat) (A : MatQ d k) (i : Fin d) (j : Fin k) :
    matQMul (scaleRowQ r c) A i j = if i = r then c * A i j else A i j := by
  dsimp only [matQMul, scaleRowQ]
  rw [sumFin_single Rat.zero_add Rat.add_zero i]
  · by_cases hir : i = r <;> simp [hir, Rat.one_mul]
  · intro l hl; simp [Ne.symm hl, Rat.zero_mul]

private lemma addRowMulQ_mul_apply {d k : Nat} (dst src : Fin d) (hne : dst ≠ src)
    (c : Rat) (A : MatQ d k) (i : Fin d) (j : Fin k) :
    matQMul (addRowMulQ dst src c) A i j =
    if i = dst then A i j + c * A src j else A i j := by
  dsimp only [matQMul, addRowMulQ]
  by_cases hid : i = dst
  · subst hid; rw [if_pos rfl]
    have hterm : ∀ l : Fin d,
        ((if i = l then (1 : Rat) else 0) + (if i = i ∧ l = src then c else 0)) * A l j =
        (if l = i then A i j else 0) + (if l = src then c * A src j else 0) := by
      intro l
      by_cases hli : l = i
      · subst hli; simp [hne, Rat.add_zero, Rat.one_mul]
      · by_cases hls : l = src
        · subst hls; simp [hne, Ne.symm hne, Rat.zero_add]
        · simp [hli, Ne.symm hli, hls, Rat.zero_add, Rat.zero_mul]
    rw [sumFin_congr hterm, sumFin_add_dist Rat.add_assoc Rat.add_comm (Rat.zero_add 0)]
    rw [sumFin_single Rat.zero_add Rat.add_zero i _ (fun l hl => by simp [hl])]
    rw [sumFin_single Rat.zero_add Rat.add_zero src _ (fun l hl => by simp [hl])]
    simp
  · simp only [hid, ↓reduceIte]
    rw [sumFin_single Rat.zero_add Rat.add_zero i]
    · simp [Rat.add_zero, Rat.one_mul]
    · intro l hl; simp [Ne.symm hl, Rat.zero_add, Rat.zero_mul]

-- Clear all rows i ≠ r in column col using row r (assuming r.val = col.val and A r col = 1)
private lemma clear_col_other_rows {d k : Nat} (A : MatQ d k) (r : Fin d) (col : Fin k)
    (hrcol : r.val = col.val) (hrr : A r col = 1)
    (hprev : ∀ (i : Fin d) (c : Fin k), c.val < col.val → A i c = if i.val = c.val then 1 else 0) :
    ∃ M : InvMatQ d,
      ∀ (i : Fin d) (c : Fin k), c.val ≤ col.val →
        matQMul M.E A i c = if i.val = c.val then 1 else 0 := by
  have hstep : ∀ (m : Nat), m ≤ d →
      ∃ M : InvMatQ d,
        matQMul M.E A r col = 1 ∧
        (∀ i : Fin d, i.val < m → i ≠ r → matQMul M.E A i col = 0) ∧
        (∀ (i : Fin d) (c : Fin k), c.val < col.val →
          matQMul M.E A i c = if i.val = c.val then 1 else 0) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨invMatQ_id d, ?_, ?_, ?_⟩
      · dsimp only [invMatQ_id]; rw [matQMul_id_left]; exact hrr
      · intro i hi; omega
      · intro i c hc; dsimp only [invMatQ_id]; rw [matQMul_id_left]; exact hprev i c hc
    | succ m ih =>
      rcases ih (by omega) with ⟨M, hMr, hMclr, hMprev⟩
      let cur := matQMul M.E A
      let rowm : Fin d := ⟨m, hm⟩
      by_cases hmr : rowm = r
      · refine ⟨M, hMr, ?_, hMprev⟩
        intro i hi hne
        have hlt : i.val < m := by
          have : i.val ≠ m := fun heq => hne (by rw [← hmr]; exact Fin.ext heq)
          omega
        exact hMclr i hlt hne
      · let Op := invMatQ_addMul rowm r hmr (-(cur rowm col))
        refine ⟨invMatQ_comp Op M, ?_, ?_, ?_⟩
        · dsimp only [invMatQ_comp, Op, invMatQ_addMul]; rw [matQMul_assoc]
          rw [addRowMulQ_mul_apply rowm r hmr, if_neg (Ne.symm hmr)]
          exact hMr
        · intro i hi hne
          dsimp only [invMatQ_comp, Op, invMatQ_addMul]; rw [matQMul_assoc]
          rw [addRowMulQ_mul_apply rowm r hmr]
          by_cases him : i = rowm
          · subst him; rw [if_pos rfl, hMr, Rat.mul_one, Rat.add_comm, Rat.neg_add_cancel]
          · rw [if_neg him]
            have hlt : i.val < m := by
              have : i.val ≠ m := fun heq => him (Fin.ext heq)
              omega
            exact hMclr i hlt hne
        · intro i c hc
          dsimp only [invMatQ_comp, Op, invMatQ_addMul]; rw [matQMul_assoc]
          rw [addRowMulQ_mul_apply rowm r hmr]
          by_cases him : i = rowm
          · subst him; rw [if_pos rfl]
            have hrc : matQMul M.E A r c = 0 := by
              rw [hMprev r c hc]
              have hne : r.val ≠ c.val := by omega
              rw [if_neg hne]
            rw [hrc, Rat.mul_zero, Rat.add_zero]
            exact hMprev rowm c hc
          · rw [if_neg him]; exact hMprev i c hc
  rcases hstep d (Nat.le_refl d) with ⟨M, hMr, hMclr, hMprev⟩
  refine ⟨M, fun i c hc => ?_⟩
  by_cases hlt : c.val < col.val
  · exact hMprev i c hlt
  · have hceq : c = col := Fin.ext (by omega)
    subst hceq
    by_cases hir : i = r
    · subst hir; rw [if_pos hrcol]; exact hMr
    · have hne : i.val ≠ c.val := by intro heq; exact hir (Fin.ext (by omega))
      rw [if_neg hne]; exact hMclr i i.isLt hir

-- Find a nonzero pivot in column col at some row p >= col.val, given injectivity of A
private lemma exists_pivot_of_injective {d k : Nat} (A : MatQ d k)
    (hinj : ∀ x : VecQ k, matQVec A x = vecQZero d → x = vecQZero k)
    (col : Fin k)
    (hprev : ∀ (i : Fin d) (c : Fin k), c.val < col.val → A i c = if i.val = c.val then 1 else 0) :
    ∃ p : Fin d, col.val ≤ p.val ∧ A p col ≠ 0 := by
  have hdec : ∀ m : Nat, m ≤ d →
      (∃ p : Fin d, p.val < m ∧ col.val ≤ p.val ∧ A p col ≠ 0) ∨
      (∀ p : Fin d, p.val < m → col.val ≤ p.val → A p col = 0) := by
    intro m hm
    induction m with
    | zero => right; intro p hp; omega
    | succ m ih =>
      rcases ih (by omega) with ⟨p, hpm, hpc, hpz⟩ | hall
      · left; exact ⟨p, by omega, hpc, hpz⟩
      · by_cases hcm : col.val ≤ m
        · by_cases hnz : A ⟨m, hm⟩ col = 0
          · right; intro p hpm hpc
            by_cases hpeq : p.val = m
            · have : p = ⟨m, hm⟩ := Fin.ext hpeq
              rw [this]; exact hnz
            · exact hall p (by omega) hpc
          · left; exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, hcm, hnz⟩
        · right; intro p hpm hpc
          exact hall p (by omega) hpc
  rcases hdec d (Nat.le_refl d) with ⟨p, _, hpc, hpz⟩ | hall
  · exact ⟨p, hpc, hpz⟩
  · -- Construct nonzero x with A x = 0: x c = -A ⟨c.val, _⟩ col for c < col, x col = 1, x c = 0 for c > col
    let x : VecQ k := fun c =>
      if hc : c.val < col.val then
        if hd : c.val < d then -(A ⟨c.val, hd⟩ col) else 0
      else if c = col then 1 else 0
    have hAx : matQVec A x = vecQZero d := by
      funext i
      dsimp only [matQVec, vecQZero]
      have hterm : ∀ c : Fin k, A i c * x c =
          (if c.val < col.val ∧ i.val = c.val then -(A i col) else 0) +
          (if c = col then A i col else 0) := by
        intro c
        dsimp only [x]
        by_cases hc : c.val < col.val
        · rw [dif_pos hc, hprev i c hc]
          have hne : c ≠ col := fun heq => by rw [heq] at hc; exact Nat.lt_irrefl _ hc
          rw [if_neg hne, Rat.add_zero]
          by_cases hic : i.val = c.val
          · have hcd : c.val < d := by have := i.isLt; omega
            rw [if_pos hic, dif_pos hcd, if_pos ⟨hc, hic⟩, Rat.one_mul]
            have hiq : (⟨c.val, hcd⟩ : Fin d) = i := Fin.ext hic.symm
            rw [hiq]
          · rw [if_neg hic, Rat.zero_mul, if_neg (by intro h; exact hic h.2)]
        · rw [dif_neg hc]
          by_cases hce : c = col
          · subst hce
            rw [if_pos rfl, if_pos rfl, if_neg (by intro h; exact hc h.1), Rat.zero_add, Rat.mul_one]
          · rw [if_neg hce, if_neg hce, if_neg (by intro h; exact hc h.1), Rat.zero_add, Rat.mul_zero]
      rw [sumFin_congr hterm, sumFin_add_dist Rat.add_assoc Rat.add_comm (Rat.zero_add 0)]
      rw [sumFin_single Rat.zero_add Rat.add_zero col (fun c => if c = col then A i col else 0)
            (fun c hc => by simp [hc])]
      simp only [↓reduceIte]
      by_cases hi : i.val < col.val
      · have hik : i.val < k := by have := col.isLt; omega
        rw [sumFin_single Rat.zero_add Rat.add_zero (⟨i.val, hik⟩ : Fin k)
              (fun c => if c.val < col.val ∧ i.val = c.val then -(A i col) else 0)
              (fun c hc => by
                rw [if_neg]; intro h; exact hc (Fin.ext h.2.symm))]
        simp only [hi, and_self, ↓reduceIte, Rat.neg_add_cancel]
      · rw [sumFin_zero_all (Rat.zero_add 0) _ (fun c => by
              rw [if_neg]; intro h; exact hi (by omega))]
        rw [Rat.zero_add]
        exact hall i i.isLt (by omega)
    have hx0 := hinj x hAx
    have hcol := congrFun hx0 col
    dsimp only [x, vecQZero] at hcol
    rw [dif_neg (Nat.lt_irrefl _), if_pos rfl] at hcol
    exact False.elim (by cases hcol)

-- Full Gaussian elimination: any injective J : MatQ d k has an invertible E : InvMatQ d
-- such that the first k rows of E * J are I_k (and in particular k ≤ d).
private lemma gauss_elim_injective {d k : Nat} (J : MatQ d k)
    (hinj : ∀ x : VecQ k, matQVec J x = vecQZero d → x = vecQZero k) :
    ∃ M : InvMatQ d,
      k ≤ d ∧
      ∀ (i : Fin d) (c : Fin k), matQMul M.E J i c = if i.val = c.val then 1 else 0 := by
  have hrec : ∀ (m : Nat), m ≤ k →
      ∃ M : InvMatQ d,
        m ≤ d ∧
        ∀ (i : Fin d) (c : Fin k), c.val < m → matQMul M.E J i c = if i.val = c.val then 1 else 0 := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨invMatQ_id d, Nat.zero_le d, fun _ _ hc => False.elim (Nat.not_lt_zero _ hc)⟩
    | succ m ih =>
      rcases ih (by omega) with ⟨M, hmd, hMprev⟩
      let A := matQMul M.E J
      have hAinj : ∀ x : VecQ k, matQVec A x = vecQZero d → x = vecQZero k := by
        intro x hx
        apply hinj x
        have h1 := congrArg (matQVec M.Einv) hx
        rw [← matQVec_mul, ← matQMul_assoc, M.left_inv, matQMul_id_left, matQVec_zero] at h1
        exact h1
      let col : Fin k := ⟨m, hm⟩
      rcases exists_pivot_of_injective A hAinj col hMprev with ⟨p, hpm, hpz⟩
      have hpm' : m ≤ p.val := hpm
      have hmd1 : m + 1 ≤ d := by have := p.isLt; omega
      let r : Fin d := ⟨m, by omega⟩
      -- Step 1: swap row r and row p
      let M1 := invMatQ_swap r p
      let A1 := matQMul M1.E A
      have hA1r : A1 r col ≠ 0 := by
        dsimp only [A1, M1, invMatQ_swap]
        rw [swapRowQ_mul_apply, if_pos rfl]
        exact hpz
      have hA1prev : ∀ (i : Fin d) (c : Fin k), c.val < m → A1 i c = if i.val = c.val then 1 else 0 := by
        intro i c hc
        dsimp only [A1, M1, invMatQ_swap]
        rw [swapRowQ_mul_apply]
        by_cases hir : i = r
        · subst hir; rw [if_pos rfl]; dsimp only [A]; rw [hMprev p c hc]
          have h1 : p.val ≠ c.val := by omega
          have h2 : r.val ≠ c.val := by change m ≠ c.val; omega
          rw [if_neg h1, if_neg h2]
        · rw [if_neg hir]
          by_cases hip : i = p
          · rw [if_pos hip, hip]; dsimp only [A]; rw [hMprev r c hc]
            have h1 : r.val ≠ c.val := by change m ≠ c.val; omega
            have h2 : p.val ≠ c.val := by omega
            rw [if_neg h1, if_neg h2]
          · rw [if_neg hip]; exact hMprev i c hc
      -- Step 2: scale row r by (A1 r col)⁻¹
      let M2 := invMatQ_scale r (A1 r col)⁻¹ (by
        intro h0
        have h1 := Rat.mul_inv_cancel (A1 r col) hA1r
        rw [h0, Rat.mul_zero] at h1
        cases h1)
      let A2 := matQMul M2.E A1
      have hA2r : A2 r col = 1 := by
        dsimp only [A2, M2, invMatQ_scale]
        rw [scaleRowQ_mul_apply, if_pos rfl, Rat.mul_comm, Rat.mul_inv_cancel _ hA1r]
      have hA2prev : ∀ (i : Fin d) (c : Fin k), c.val < m → A2 i c = if i.val = c.val then 1 else 0 := by
        intro i c hc
        dsimp only [A2, M2, invMatQ_scale]
        rw [scaleRowQ_mul_apply]
        by_cases hir : i = r
        · rw [if_pos hir, hir, hA1prev r c hc]
          have hne : r.val ≠ c.val := by change m ≠ c.val; omega
          rw [if_neg hne, Rat.mul_zero]
        · rw [if_neg hir]; exact hA1prev i c hc
      -- Step 3: clear all other rows in column col
      rcases clear_col_other_rows A2 r col rfl hA2r hA2prev with ⟨M3, hM3⟩
      let Mtot := invMatQ_comp M3 (invMatQ_comp M2 (invMatQ_comp M1 M))
      refine ⟨Mtot, hmd1, fun i c hc => ?_⟩
      have heq : matQMul Mtot.E J = matQMul M3.E A2 := by
        dsimp only [Mtot, A2, A1, A, invMatQ_comp]
        simp only [matQMul_assoc]
      rw [heq]
      exact hM3 i c (show c.val ≤ m by omega)
  rcases hrec k (Nat.le_refl k) with ⟨M, hkd, hM⟩
  exact ⟨M, hkd, fun i c => hM i c c.isLt⟩

private lemma matQ_left_inv_of_injective {d k : Nat} (J : MatQ d k)
    (hinj : ∀ x : VecQ k, matQVec J x = vecQZero d → x = vecQZero k) :
    ∃ L : MatQ k d, matQMul L J = matQId k := by
  rcases gauss_elim_injective J hinj with ⟨M, hkd, hM⟩
  refine ⟨fun i j => M.E ⟨i.val, by have := i.isLt; omega⟩ j, ?_⟩
  funext i c
  have h := hM ⟨i.val, by have := i.isLt; omega⟩ c
  dsimp only [matQMul, matQId] at h ⊢
  rw [h]
  by_cases hic : i = c
  · subst hic; simp
  · have hne : i.val ≠ c.val := fun heq => hic (Fin.ext heq)
    simp [hic, hne]

private lemma matQ_inv_of_injective_sq {k : Nat} (A : MatQ k k)
    (hinj : ∀ x : VecQ k, matQVec A x = vecQZero k → x = vecQZero k) :
    ∃ Ainv : MatQ k k, matQMul Ainv A = matQId k ∧ matQMul A Ainv = matQId k := by
  rcases gauss_elim_injective A hinj with ⟨M, _, hM⟩
  have hEA : matQMul M.E A = matQId k := by
    funext i c
    rw [hM i c]
    dsimp only [matQId]
    by_cases hic : i = c
    · subst hic; simp
    · have hne : i.val ≠ c.val := fun heq => hic (Fin.ext heq)
      simp [hic, hne]
  have hAE : matQMul A M.E = matQId k := by
    have hAeq : A = M.Einv := by
      calc A = matQMul (matQId k) A := (matQMul_id_left A).symm
        _ = matQMul (matQMul M.Einv M.E) A := by rw [M.left_inv]
        _ = matQMul M.Einv (matQMul M.E A) := matQMul_assoc _ _ _
        _ = matQMul M.Einv (matQId k) := by rw [hEA]
        _ = M.Einv := matQMul_id_right _
    rw [hAeq, M.left_inv]
  exact ⟨M.E, hEA, hAE⟩



-- ============================================================================
-- Section 3: Parts 1, 2, 3 (Lefschetz, Substructure, Weil Positivity & Split)
-- ============================================================================

private def matCTranspose_def {K : OrderedFieldS} {m n : Nat} (A : MatC K m n) :
    MatC K n m := fun i j => A j i

private lemma matCTranspose_mul (K : OrderedFieldS) {m k n : Nat}
    (A : MatC K m k) (B : MatC K k n) :
    matCTranspose_def (matCMul K A B) = matCMul K (matCTranspose_def B) (matCTranspose_def A) := by
  funext i j
  dsimp only [matCTranspose_def, matCMul]
  apply sumFin_congr; intro r
  exact cMul_comm K _ _

private lemma matQToC_transpose (K : OrderedFieldS) {m n : Nat} (A : MatQ m n) :
    matQToC K (matQTranspose A) = matCTranspose_def (matQToC K A) := rfl

private lemma matCMul_sumFin_left (K : OrderedFieldS) {m k n l : Nat}
    (As : Fin l → MatC K m k) (B : MatC K k n) :
    matCMul K (sumFin (matCZero K m k) (matCAdd K) l As) B =
    sumFin (matCZero K m n) (matCAdd K) l (fun r => matCMul K (As r) B) := by
  induction l with
  | zero => exact matCMul_zero_left K B
  | succ l ih =>
    dsimp only [sumFin]
    rw [matCMul_add_left, ih (fun r => As r.castSucc)]

private lemma matCMul_sumFin_right (K : OrderedFieldS) {m k n l : Nat}
    (A : MatC K m k) (Bs : Fin l → MatC K k n) :
    matCMul K A (sumFin (matCZero K k n) (matCAdd K) l Bs) =
    sumFin (matCZero K m n) (matCAdd K) l (fun r => matCMul K A (Bs r)) := by
  induction l with
  | zero => exact matCMul_zero_right K A
  | succ l ih =>
    dsimp only [sumFin]
    rw [matCMul_add_right, ih (fun r => Bs r.castSucc)]

-- Part 1: Lefschetz Decomposition -> Global Polarization

private lemma lefschetz_pi_hodge_compat {K : OrderedFieldS} {d n m : Nat}
    {H : PureHodgeStructure K d n} {dims : Fin m → Nat}
    {pieces : ∀ r : Fin m, PureHodgeStructure K (dims r) n}
    (L : LefschetzDecomposition H m dims pieces)
    (r : Fin m) (p : Fin (n + 1)) :
    matCMul K ((pieces r).P p) (matQToC K (L.Pi r)) =
    matCMul K (matQToC K (L.Pi r)) (H.P p) := by
  symm
  calc matCMul K (matQToC K (L.Pi r)) (H.P p)
      = matCMul K (matCMul K (matQToC K (L.Pi r)) (H.P p)) (matCId K d) := (matCMul_id_right K _).symm
    _ = matCMul K (matCMul K (matQToC K (L.Pi r)) (H.P p))
          (matQToC K (sumFin (matQZero d d) matQAdd m (fun s => matQMul (L.E s) (L.Pi s)))) := by
          rw [L.sum_e_pi, matQToC_id]
    _ = sumFin (matCZero K (dims r) d) (matCAdd K) m (fun s =>
          matCMul K (matCMul K (matQToC K (L.Pi r)) (H.P p))
            (matCMul K (matQToC K (L.E s)) (matQToC K (L.Pi s)))) := by
          rw [matQToC_sumFin, matCMul_sumFin_right]
          apply sumFin_congr; intro s; rw [matQToC_mul]
    _ = matCMul K (matCMul K (matQToC K (L.Pi r)) (H.P p))
          (matCMul K (matQToC K (L.E r)) (matQToC K (L.Pi r))) := by
          apply sumFin_single (fun A => by funext i j; exact cZero_add K _)
                              (fun A => by funext i j; exact cAdd_zero K _) r
          intro s hs
          rw [matCMul_assoc, ← matCMul_assoc (K := K) (H.P p), L.hodge_compat s p,
              ← matCMul_assoc, ← matCMul_assoc, ← matQToC_mul, L.pi_e_other r s (Ne.symm hs),
              matQToC_zero, matCMul_zero_left, matCMul_zero_left]
    _ = matCMul K ((pieces r).P p) (matQToC K (L.Pi r)) := by
          rw [matCMul_assoc, ← matCMul_assoc (K := K) (H.P p), L.hodge_compat r p,
              ← matCMul_assoc, ← matCMul_assoc, ← matQToC_mul, L.pi_e_self r,
              matQToC_id, matCMul_id_left]

private lemma matQ_pullback_symm {d k n : Nat} (A : MatQ d k) (Q : MatQ d d)
    (hsymm : ∀ i j, Q j i = signPowQ n * Q i j) (a b : Fin k) :
    matQMul (matQTranspose A) (matQMul Q A) b a =
    signPowQ n * matQMul (matQTranspose A) (matQMul Q A) a b := by
  dsimp only [matQMul, matQTranspose]
  rw [sumFin_map (fun x => signPowQ n * x) (Rat.mul_zero _) (fun x y => Rat.mul_add _ x y)]
  have h1 : ∀ i : Fin d, A i b * sumFin (0 : Rat) (· + ·) d (fun j => Q i j * A j a) =
      sumFin (0 : Rat) (· + ·) d (fun j => A i b * (Q i j * A j a)) :=
    fun i => sumFin_map (fun x => A i b * x) (Rat.mul_zero _) (fun x y => Rat.mul_add _ x y) _
  rw [sumFin_congr h1, sumFin_swap Rat.add_assoc Rat.add_comm Rat.zero_add]
  apply sumFin_congr; intro j
  rw [sumFin_map (fun x => A j a * x) (Rat.mul_zero _) (fun x y => Rat.mul_add _ x y)]
  rw [sumFin_map (fun x => signPowQ n * x) (Rat.mul_zero _) (fun x y => Rat.mul_add _ x y)]
  apply sumFin_congr; intro i
  rw [hsymm j i]
  calc A i b * (signPowQ n * Q j i * A j a)
      = signPowQ n * (A i b * (Q j i * A j a)) := by
          rw [Rat.mul_assoc (signPowQ n), ← Rat.mul_assoc (A i b), Rat.mul_comm (A i b) (signPowQ n), Rat.mul_assoc]
    _ = signPowQ n * (A j a * (Q j i * A i b)) := by
          congr 1; rw [Rat.mul_comm (Q j i) (A j a), ← Rat.mul_assoc, Rat.mul_comm (A i b) (A j a), Rat.mul_assoc, Rat.mul_comm (A i b) (Q j i)]

private lemma sumFin_matQ_apply {m n l : Nat} (f : Fin l → MatQ m n) (i : Fin m) (j : Fin n) :
    sumFin (matQZero m n) matQAdd l f i j = sumFin (0 : Rat) (· + ·) l (fun r => f r i j) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    dsimp only [sumFin, matQAdd]
    exact congrArg (· + f (Fin.last l) i j) (ih (fun r => f r.castSucc))

private theorem part1_lefschetz {K : OrderedFieldS} {d n m : Nat}
    {H : PureHodgeStructure K d n} {dims : Fin m → Nat}
    {pieces : ∀ r : Fin m, PureHodgeStructure K (dims r) n}
    (L : LefschetzDecomposition H m dims pieces)
    (Qs : ∀ r : Fin m, MatQ (dims r) (dims r))
    (hQs : ∀ r, IsPolarization (pieces r) (Qs r)) :
    IsPolarization H (lefschetzPolarization L Qs) := by
  refine ⟨?_, ?_, ?_⟩
  · -- symm
    intro i j
    dsimp only [lefschetzPolarization]
    rw [sumFin_matQ_apply, sumFin_matQ_apply]
    rw [sumFin_map (fun x => signPowQ n * x) (Rat.mul_zero _) (fun x y => Rat.mul_add _ x y)]
    apply sumFin_congr; intro r
    exact matQ_pullback_symm (L.Pi r) (Qs r) (hQs r).symm i j
  · -- hr1
    intro p p' hpp' u v hu hv
    dsimp only [lefschetzPolarization]
    rw [matQToC_sumFin, bilinearC_sumFin_mat]
    apply sumFin_zero_all (cZero_add K _)
    intro r
    rw [bilinearC_pullback]
    have hur : matCVec K ((pieces r).P p) (matCVec K (matQToC K (L.Pi r)) u) =
        matCVec K (matQToC K (L.Pi r)) u := by
      rw [← matCVec_mul, lefschetz_pi_hodge_compat L r p, matCVec_mul, hu]
    have hvr : matCVec K ((pieces r).P p') (matCVec K (matQToC K (L.Pi r)) v) =
        matCVec K (matQToC K (L.Pi r)) v := by
      rw [← matCVec_mul, lefschetz_pi_hodge_compat L r p', matCVec_mul, hv]
    exact (hQs r).hr1 p p' hpp' _ _ hur hvr
  · -- hr2
    intro p v hv hvne
    dsimp only [lefschetzPolarization]
    rw [matQToC_sumFin, bilinearC_sumFin_mat]
    let term : Fin m → ComplexK K := fun r =>
      cMul K (iPowZ K (2 * (p.val : Int) - (n : Int)))
        (bilinearC K (matQToC K (Qs r))
          (matCVec K (matQToC K (L.Pi r)) v)
          (vecCConj K (matCVec K (matQToC K (L.Pi r)) v)))
    have hval : cMul K (iPowZ K (2 * (p.val : Int) - (n : Int)))
        (sumFin (cZero K) (cAdd K) m (fun r =>
          bilinearC K (matQToC K (matQMul (matQTranspose (L.Pi r)) (matQMul (Qs r) (L.Pi r)))) v (vecCConj K v))) =
        sumFin (cZero K) (cAdd K) m term := by
      rw [sumFin_map (cMul K (iPowZ K (2 * (p.val : Int) - (n : Int)))) (cMul_zero K _) (cLeft_distrib K _)]
      apply sumFin_congr; intro r
      dsimp only [term]
      rw [bilinearC_pullback, matCVec_conj, matQToC_conj]
    rw [hval]
    have hre : (sumFin (cZero K) (cAdd K) m term).re =
        sumFin K.zero K.add m (fun r => (term r).re) :=
      sumFin_map ComplexK.re rfl (fun _ _ => rfl) term
    have him : (sumFin (cZero K) (cAdd K) m term).im =
        sumFin K.zero K.add m (fun r => (term r).im) :=
      sumFin_map ComplexK.im rfl (fun _ _ => rfl) term
    have hvr : ∀ r, matCVec K ((pieces r).P p) (matCVec K (matQToC K (L.Pi r)) v) =
        matCVec K (matQToC K (L.Pi r)) v := by
      intro r; rw [← matCVec_mul, lefschetz_pi_hodge_compat L r p, matCVec_mul, hv]
    have hpiece : ∀ r, (K.lt K.zero (term r).re ∨ (term r).re = K.zero) ∧ (term r).im = K.zero := by
      intro r
      by_cases h0 : matCVec K (matQToC K (L.Pi r)) v = vecCZero K (dims r)
      · have ht0 : term r = cZero K := by
          dsimp only [term]; rw [h0, bilinearC_zero_left, cMul_zero]
        rw [ht0]; exact ⟨Or.inr rfl, rfl⟩
      · have h2 := (hQs r).hr2 p _ (hvr r) h0
        exact ⟨Or.inl h2.1, h2.2⟩
    have hex : ∃ r0 : Fin m, matCVec K (matQToC K (L.Pi r0)) v ≠ vecCZero K (dims r0) := by
      apply Classical.byContradiction; intro hall
      apply hvne
      funext i
      have hv_eq : v i = matCVec K (matCId K d) v i := (congrFun (matCVec_id K v) i).symm
      rw [hv_eq, ← matQToC_id, ← L.sum_e_pi, matQToC_sumFin, matCVec_sumFin_mat]
      apply sumFin_zero_all (cZero_add K _)
      intro r
      have hr0 : matCVec K (matQToC K (L.Pi r)) v = vecCZero K (dims r) := by
        apply Classical.byContradiction; intro hne; exact hall ⟨r, hne⟩
      rw [matQToC_mul, matCVec_mul, hr0, matCVec_zero]
      rfl
    rcases hex with ⟨r0, hr0⟩
    have hr0_pos : K.lt K.zero (term r0).re := ((hQs r0).hr2 p _ (hvr r0) hr0).1
    constructor
    · rw [hre]
      exact sumFin_pos_of_nonneg K (fun r => (term r).re) (fun r => (hpiece r).1) ⟨r0, hr0_pos⟩
    · rw [him]
      exact sumFin_zero_all (K.zero_add K.zero) _ (fun r => (hpiece r).2)

-- Part 2: Every Hodge Substructure of a Polarizable Hodge Structure is Polarizable

private theorem part2_substructure {K : OrderedFieldS} {d k n : Nat}
    {H : PureHodgeStructure K d n} {Q : MatQ d d} (hQ : IsPolarization H Q)
    {W : PureHodgeStructure K k n} {J : MatQ d k} (hSub : IsHodgeSubstructure H W J) :
    IsPolarization W (matQMul (matQTranspose J) (matQMul Q J)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact matQ_pullback_symm J Q hQ.symm
  · intro p p' hpp' u v hu hv
    rw [bilinearC_pullback]
    have hJu : matCVec K (H.P p) (matCVec K (matQToC K J) u) = matCVec K (matQToC K J) u := by
      rw [← matCVec_mul, hSub.compat p, matCVec_mul, hu]
    have hJv : matCVec K (H.P p') (matCVec K (matQToC K J) v) = matCVec K (matQToC K J) v := by
      rw [← matCVec_mul, hSub.compat p', matCVec_mul, hv]
    exact hQ.hr1 p p' hpp' _ _ hJu hJv
  · intro p v hv hvne
    rw [bilinearC_pullback]
    have hJc : matCVec K (matQToC K J) (vecCConj K v) = vecCConj K (matCVec K (matQToC K J) v) := by
      rw [matCVec_conj, matQToC_conj]
    rw [hJc]
    have hJv : matCVec K (H.P p) (matCVec K (matQToC K J) v) = matCVec K (matQToC K J) v := by
      rw [← matCVec_mul, hSub.compat p, matCVec_mul, hv]
    have hJv_ne : matCVec K (matQToC K J) v ≠ vecCZero K d := by
      rcases matQ_left_inv_of_injective J hSub.injective with ⟨L, hLJ⟩
      intro h0
      apply hvne
      calc v = matCVec K (matCId K k) v := (matCVec_id K v).symm
        _ = matCVec K (matQToC K (matQMul L J)) v := by rw [hLJ, matQToC_id]
        _ = matCVec K (matQToC K L) (matCVec K (matQToC K J) v) := by rw [matQToC_mul, matCVec_mul]
        _ = vecCZero K k := by rw [h0, matCVec_zero]
    exact hQ.hr2 p _ hJv hJv_ne

-- Part 3: Global Weil Positivity, Non-Degeneracy & Orthogonal Complement Splitting

private lemma part3_weil_pos {K : OrderedFieldS} {d n : Nat}
    {H : PureHodgeStructure K d n} {Q : MatQ d d} (hQ : IsPolarization H Q)
    (v : VecC K d) (hvne : v ≠ vecCZero K d) :
    let val := bilinearC K (matQToC K Q) (matCVec K (weilOp H) v) (vecCConj K v)
    K.lt K.zero val.re ∧ val.im = K.zero := by
  let vp : Fin (n + 1) → VecC K d := fun p => matCVec K (H.P p) v
  have hv_decomp : v = fun i => sumFin (cZero K) (cAdd K) (n + 1) (fun p => vp p i) := by
    funext i
    rw [← matCVec_sumFin_mat, H.complete, matCVec_id]
  have hconj_decomp : vecCConj K v =
      fun i => sumFin (cZero K) (cAdd K) (n + 1) (fun p => vecCConj K (vp p) i) := by
    funext i
    dsimp only [vecCConj]
    rw [congrFun hv_decomp i]
    exact sumFin_map (cConj K) (cConj_zero K) (cConj_add K) (fun p => vp p i)
  have hweil_decomp : matCVec K (weilOp H) v =
      fun i => sumFin (cZero K) (cAdd K) (n + 1)
        (fun p => cMul K (iPowZ K (2 * (p.val : Int) - (n : Int))) (vp p i)) := by
    funext i
    dsimp only [weilOp]
    rw [matCVec_sumFin_mat]
    apply sumFin_congr; intro p
    rw [matCVec_smul_mat]
  let term : Fin (n + 1) → ComplexK K := fun p =>
    cMul K (iPowZ K (2 * (p.val : Int) - (n : Int)))
      (bilinearC K (matQToC K Q) (vp p) (vecCConj K (vp p)))
  have hvp_in : ∀ p : Fin (n + 1), matCVec K (H.P p) (vp p) = vp p := by
    intro p; dsimp only [vp]; rw [← matCVec_mul, H.idem]
  have hvp_conj_in : ∀ p' : Fin (n + 1),
      matCVec K (H.P ⟨n - p'.val, Nat.lt_succ_of_le (Nat.sub_le n p'.val)⟩) (vecCConj K (vp p')) =
      vecCConj K (vp p') := by
    intro p'
    rw [← H.conj_symm p', ← matCVec_conj, hvp_in p']
  have hval : bilinearC K (matQToC K Q) (matCVec K (weilOp H) v) (vecCConj K v) =
      sumFin (cZero K) (cAdd K) (n + 1) term := by
    rw [hweil_decomp, hconj_decomp, bilinearC_sumFin_left]
    apply sumFin_congr; intro p
    rw [bilinearC_smul_left, bilinearC_sumFin_right]
    congr 1
    apply sumFin_single (cZero_add K) (cAdd_zero K) p
    intro p' hp'
    have hne : p.val + (n - p'.val) ≠ n := by
      have hp1 := p.isLt; have hp2 := p'.isLt
      intro heq; apply hp'; apply Fin.ext; omega
    exact hQ.hr1 p ⟨n - p'.val, Nat.lt_succ_of_le (Nat.sub_le n p'.val)⟩ hne
      (vp p) (vecCConj K (vp p')) (hvp_in p) (hvp_conj_in p')
  change K.lt K.zero (bilinearC K (matQToC K Q) (matCVec K (weilOp H) v) (vecCConj K v)).re ∧
         (bilinearC K (matQToC K Q) (matCVec K (weilOp H) v) (vecCConj K v)).im = K.zero
  rw [hval]
  have hre : (sumFin (cZero K) (cAdd K) (n + 1) term).re =
      sumFin K.zero K.add (n + 1) (fun p => (term p).re) :=
    sumFin_map ComplexK.re rfl (fun _ _ => rfl) term
  have him : (sumFin (cZero K) (cAdd K) (n + 1) term).im =
      sumFin K.zero K.add (n + 1) (fun p => (term p).im) :=
    sumFin_map ComplexK.im rfl (fun _ _ => rfl) term
  have hpiece : ∀ p, (K.lt K.zero (term p).re ∨ (term p).re = K.zero) ∧ (term p).im = K.zero := by
    intro p
    by_cases h0 : vp p = vecCZero K d
    · have ht0 : term p = cZero K := by
        dsimp only [term]; rw [h0, bilinearC_zero_left, cMul_zero]
      rw [ht0]; exact ⟨Or.inr rfl, rfl⟩
    · have h2 := hQ.hr2 p (vp p) (hvp_in p) h0
      exact ⟨Or.inl h2.1, h2.2⟩
  have hex : ∃ p0 : Fin (n + 1), vp p0 ≠ vecCZero K d := by
    apply Classical.byContradiction; intro hall
    apply hvne
    funext i
    rw [congrFun hv_decomp i]
    apply sumFin_zero_all (cZero_add K _)
    intro p
    have hp0 : vp p = vecCZero K d := by
      apply Classical.byContradiction; intro hne; exact hall ⟨p, hne⟩
    rw [hp0]; rfl
  rcases hex with ⟨p0, hp0⟩
  have hp0_pos : K.lt K.zero (term p0).re := (hQ.hr2 p0 (vp p0) (hvp_in p0) hp0).1
  constructor
  · rw [hre]
    exact sumFin_pos_of_nonneg K (fun p => (term p).re) (fun p => (hpiece p).1) ⟨p0, hp0_pos⟩
  · rw [him]
    exact sumFin_zero_all (K.zero_add K.zero) _ (fun p => (hpiece p).2)

private lemma polarization_nondeg_Q {K : OrderedFieldS} {d n : Nat}
    {H : PureHodgeStructure K d n} {Q : MatQ d d} (hQ : IsPolarization H Q) :
    ∀ x : VecQ d, matQVec Q x = vecQZero d → x = vecQZero d := by
  intro x hQx
  let xC : VecC K d := fun i => cOfRat K (x i)
  have hxC_conj : vecCConj K xC = xC := by
    funext i; exact cConj_ofRat K (x i)
  have hQxC : matCVec K (matQToC K Q) xC = vecCZero K d := by
    funext i
    dsimp only [matCVec, matQToC, xC, vecCZero]
    have h0 := congrFun hQx i
    dsimp only [matQVec, vecQZero] at h0
    have hconv : sumFin (cZero K) (cAdd K) d (fun j => cMul K (cOfRat K (Q i j)) (cOfRat K (x j))) =
        cOfRat K (sumFin (0 : Rat) (· + ·) d (fun j => Q i j * x j)) := by
      rw [sumFin_map (cOfRat K) (cOfRat_zero K) (cOfRat_add K)]
      apply sumFin_congr; intro j; exact (cOfRat_mul K _ _).symm
    rw [hconv, h0, cOfRat_zero]
  have hxC0 : xC = vecCZero K d := by
    apply Classical.byContradiction; intro hne
    have hpos := (part3_weil_pos hQ xC hne).1
    have hbil0 : bilinearC K (matQToC K Q) (matCVec K (weilOp H) xC) (vecCConj K xC) = cZero K := by
      rw [hxC_conj]
      dsimp only [bilinearC]
      apply sumFin_zero_all (cZero_add K _)
      intro i
      have hi := congrFun hQxC i
      dsimp only [matCVec, vecCZero] at hi
      rw [hi, cMul_zero]
    rw [hbil0] at hpos
    exact K.lt_irrefl K.zero hpos
  funext i
  have hi := congrArg ComplexK.re (congrFun hxC0 i)
  exact (ratCastF_eq_zero_iff K (x i)).mp hi

private lemma polarization_adjoint {K : OrderedFieldS} {d n : Nat}
    {H : PureHodgeStructure K d n} {Q : MatQ d d} (hQ : IsPolarization H Q)
    (p : Fin (n + 1)) :
    matCMul K (matQToC K Q) (H.P p) =
    matCMul K (matCTranspose_def (H.P ⟨n - p.val, Nat.lt_succ_of_le (Nat.sub_le n p.val)⟩)) (matQToC K Q) := by
  let q : Fin (n + 1) := ⟨n - p.val, Nat.lt_succ_of_le (Nat.sub_le n p.val)⟩
  let e : Fin d → VecC K d := fun a b => if b = a then cOne K else cZero K
  have hbil_mat : ∀ (M : MatC K d d) (i j : Fin d),
      bilinearC K (matQToC K Q) (e i) (matCVec K M (e j)) = matCMul K (matQToC K Q) M i j := by
    intro M i j
    dsimp only [bilinearC, matCVec, matCMul]
    rw [sumFin_single (cZero_add K) (cAdd_zero K) i _ (fun a ha => by dsimp only [e]; rw [if_neg ha, cZero_mul])]
    dsimp only [e]; rw [if_pos rfl, cOne_mul]
    apply sumFin_congr; intro r
    congr 1
    rw [sumFin_single (cZero_add K) (cAdd_zero K) j _ (fun b hb => by rw [if_neg hb, cMul_zero])]
    rw [if_pos rfl, cMul_one]
  have hbil_mat_left : ∀ (M : MatC K d d) (i j : Fin d),
      bilinearC K (matQToC K Q) (matCVec K M (e i)) (e j) =
      matCMul K (matCTranspose_def M) (matQToC K Q) i j := by
    intro M i j
    dsimp only [bilinearC, matCVec, matCMul, matCTranspose_def]
    apply sumFin_congr; intro r
    have h1 : sumFin (cZero K) (cAdd K) d (fun b => cMul K (M r b) (e i b)) = M r i := by
      rw [sumFin_single (cZero_add K) (cAdd_zero K) i _ (fun b hb => by dsimp only [e]; rw [if_neg hb, cMul_zero])]
      dsimp only [e]; rw [if_pos rfl, cMul_one]
    have h2 : sumFin (cZero K) (cAdd K) d (fun b => cMul K (matQToC K Q r b) (e j b)) = matQToC K Q r j := by
      rw [sumFin_single (cZero_add K) (cAdd_zero K) j _ (fun b hb => by dsimp only [e]; rw [if_neg hb, cMul_zero])]
      dsimp only [e]; rw [if_pos rfl, cMul_one]
    rw [h1, h2]
  funext i j
  rw [← hbil_mat (H.P p) i j, ← hbil_mat_left (H.P q) i j]
  have hei : e i = fun b => sumFin (cZero K) (cAdd K) (n + 1) (fun r => matCVec K (H.P r) (e i) b) := by
    funext b; rw [← matCVec_sumFin_mat, H.complete, matCVec_id]
  have hej : e j = fun b => sumFin (cZero K) (cAdd K) (n + 1) (fun s => matCVec K (H.P s) (e j) b) := by
    funext b; rw [← matCVec_sumFin_mat, H.complete, matCVec_id]
  have hL : bilinearC K (matQToC K Q) (e i) (matCVec K (H.P p) (e j)) =
      bilinearC K (matQToC K Q) (matCVec K (H.P q) (e i)) (matCVec K (H.P p) (e j)) := by
    have hL1 : bilinearC K (matQToC K Q) (e i) (matCVec K (H.P p) (e j)) =
        bilinearC K (matQToC K Q) (fun b => sumFin (cZero K) (cAdd K) (n + 1) (fun r => matCVec K (H.P r) (e i) b))
          (matCVec K (H.P p) (e j)) := congrArg (fun u => bilinearC K (matQToC K Q) u (matCVec K (H.P p) (e j))) hei
    rw [hL1, bilinearC_sumFin_left]
    apply sumFin_single (cZero_add K) (cAdd_zero K) q
    intro r hr
    have hne : r.val + p.val ≠ n := by
      have hp1 := p.isLt; intro heq; apply hr; apply Fin.ext; dsimp only [q]; omega
    exact hQ.hr1 r p hne _ _ (by rw [← matCVec_mul, H.idem]) (by rw [← matCVec_mul, H.idem])
  have hR : bilinearC K (matQToC K Q) (matCVec K (H.P q) (e i)) (e j) =
      bilinearC K (matQToC K Q) (matCVec K (H.P q) (e i)) (matCVec K (H.P p) (e j)) := by
    have hR1 : bilinearC K (matQToC K Q) (matCVec K (H.P q) (e i)) (e j) =
        bilinearC K (matQToC K Q) (matCVec K (H.P q) (e i))
          (fun b => sumFin (cZero K) (cAdd K) (n + 1) (fun s => matCVec K (H.P s) (e j) b)) :=
      congrArg (fun v => bilinearC K (matQToC K Q) (matCVec K (H.P q) (e i)) v) hej
    rw [hR1, bilinearC_sumFin_right]
    apply sumFin_single (cZero_add K) (cAdd_zero K) p
    intro s hs
    have hne : q.val + s.val ≠ n := by
      have hp1 := p.isLt; intro heq; apply hs; apply Fin.ext; dsimp only [q] at heq; omega
    exact hQ.hr1 q s hne _ _ (by rw [← matCVec_mul, H.idem]) (by rw [← matCVec_mul, H.idem])
  rw [hL, hR]

private theorem part3_splitting {K : OrderedFieldS} {d k n : Nat}
    {H : PureHodgeStructure K d n} {Q : MatQ d d} (hQ : IsPolarization H Q)
    {W : PureHodgeStructure K k n} {J : MatQ d k} (hSub : IsHodgeSubstructure H W J) :
    ∃ PiW : MatQ k d,
      matQMul PiW J = matQId k ∧
      (∀ p : Fin (n + 1),
        matCMul K (W.P p) (matQToC K PiW) = matCMul K (matQToC K PiW) (H.P p)) ∧
      (∀ (w : VecQ k) (y : VecQ d),
        matQVec PiW y = vecQZero k → bilinearQ Q (matQVec J w) y = 0) := by
  let QW := matQMul (matQTranspose J) (matQMul Q J)
  have hQW : IsPolarization W QW := part2_substructure hQ hSub
  rcases matQ_inv_of_injective_sq QW (polarization_nondeg_Q hQW) with ⟨QWinv, hL, hR⟩
  let PiW : MatQ k d := matQMul QWinv (matQMul (matQTranspose J) Q)
  refine ⟨PiW, ?_, ?_, ?_⟩
  · -- PiW * J = I_k
    dsimp only [PiW]
    rw [matQMul_assoc, matQMul_assoc]
    exact hL
  · -- W.P p * PiW = PiW * H.P p
    intro p
    let q : Fin (n + 1) := ⟨n - p.val, Nat.lt_succ_of_le (Nat.sub_le n p.val)⟩
    have hkey : matCMul K (matQToC K QW) (matCMul K (matQToC K PiW) (H.P p)) =
        matCMul K (matQToC K QW) (matCMul K (W.P p) (matQToC K PiW)) := by
      have hQPi : matQMul QW PiW = matQMul (matQTranspose J) Q := by
        dsimp only [PiW]; rw [← matQMul_assoc, hR, matQMul_id_left]
      calc matCMul K (matQToC K QW) (matCMul K (matQToC K PiW) (H.P p))
          = matCMul K (matQToC K (matQMul QW PiW)) (H.P p) := by rw [← matCMul_assoc, ← matQToC_mul]
        _ = matCMul K (matQToC K (matQTranspose J)) (matCMul K (matQToC K Q) (H.P p)) := by
              rw [hQPi, matQToC_mul, matCMul_assoc]
        _ = matCMul K (matQToC K (matQTranspose J))
              (matCMul K (matCTranspose_def (H.P q)) (matQToC K Q)) := by
              rw [polarization_adjoint hQ p]
        _ = matCMul K (matCTranspose_def (matCMul K (H.P q) (matQToC K J))) (matQToC K Q) := by
              rw [← matCMul_assoc, matQToC_transpose, ← matCTranspose_mul]
        _ = matCMul K (matCTranspose_def (matCMul K (matQToC K J) (W.P q))) (matQToC K Q) := by
              rw [hSub.compat q]
        _ = matCMul K (matCTranspose_def (W.P q)) (matQToC K (matQMul (matQTranspose J) Q)) := by
              rw [matCTranspose_mul, matCMul_assoc, ← matQToC_transpose, ← matQToC_mul]
        _ = matCMul K (matCTranspose_def (W.P q)) (matCMul K (matQToC K QW) (matQToC K PiW)) := by
              rw [← hQPi, matQToC_mul]
        _ = matCMul K (matCMul K (matQToC K QW) (W.P p)) (matQToC K PiW) := by
              rw [← matCMul_assoc, ← polarization_adjoint hQW p]
        _ = matCMul K (matQToC K QW) (matCMul K (W.P p) (matQToC K PiW)) := matCMul_assoc K _ _ _
    symm
    calc matCMul K (matQToC K PiW) (H.P p)
        = matCMul K (matCId K k) (matCMul K (matQToC K PiW) (H.P p)) := (matCMul_id_left K _).symm
      _ = matCMul K (matQToC K QWinv) (matCMul K (matQToC K QW) (matCMul K (matQToC K PiW) (H.P p))) := by
            rw [← matQToC_id, ← hL, matQToC_mul, matCMul_assoc]
      _ = matCMul K (matQToC K QWinv) (matCMul K (matQToC K QW) (matCMul K (W.P p) (matQToC K PiW))) := by
            rw [hkey]
      _ = matCMul K (W.P p) (matQToC K PiW) := by
            rw [← matCMul_assoc, ← matQToC_mul, hL, matQToC_id, matCMul_id_left]
  · -- Orthogonality: PiW y = 0 -> bilinearQ Q (J w) y = 0
    intro w y hy
    have hJQy : matQVec (matQMul (matQTranspose J) Q) y = vecQZero k := by
      calc matQVec (matQMul (matQTranspose J) Q) y
          = matQVec (matQMul QW PiW) y := by
              dsimp only [PiW]; rw [← matQMul_assoc, hR, matQMul_id_left]
        _ = matQVec QW (matQVec PiW y) := matQVec_mul _ _ _
        _ = vecQZero k := by rw [hy, matQVec_zero]
    dsimp only [bilinearQ, matQVec]
    have h1 : ∀ i : Fin d,
        sumFin (0 : Rat) (· + ·) k (fun a => J i a * w a) *
          sumFin (0 : Rat) (· + ·) d (fun j => Q i j * y j) =
        sumFin (0 : Rat) (· + ·) k (fun a =>
          w a * (J i a * sumFin (0 : Rat) (· + ·) d (fun j => Q i j * y j))) := by
      intro i
      rw [sumFin_map (fun t => t * sumFin (0 : Rat) (· + ·) d (fun j => Q i j * y j))
            (Rat.zero_mul _) (fun a b => Rat.add_mul a b _)]
      apply sumFin_congr; intro a
      rw [Rat.mul_comm (J i a) (w a), Rat.mul_assoc]
    rw [sumFin_congr h1, sumFin_swap Rat.add_assoc Rat.add_comm Rat.zero_add]
    apply sumFin_zero_all (Rat.zero_add 0)
    intro a
    rw [← sumFin_map (fun t => w a * t) (Rat.mul_zero _) (fun x y => Rat.mul_add _ x y)]
    have ha := congrFun hJQy a
    dsimp only [matQVec, matQMul, matQTranspose, vecQZero] at ha
    have h2 : sumFin (0 : Rat) (· + ·) d (fun i => J i a * sumFin (0 : Rat) (· + ·) d (fun j => Q i j * y j)) =
        sumFin (0 : Rat) (· + ·) d (fun j => sumFin (0 : Rat) (· + ·) d (fun i => J i a * Q i j) * y j) := by
      have h3 : ∀ i : Fin d, J i a * sumFin (0 : Rat) (· + ·) d (fun j => Q i j * y j) =
          sumFin (0 : Rat) (· + ·) d (fun j => J i a * Q i j * y j) := by
        intro i
        rw [sumFin_map (fun t => J i a * t) (Rat.mul_zero _) (fun x y => Rat.mul_add _ x y)]
        apply sumFin_congr; intro j; exact (Rat.mul_assoc _ _ _).symm
      rw [sumFin_congr h3, sumFin_swap Rat.add_assoc Rat.add_comm Rat.zero_add]
      apply sumFin_congr; intro j
      exact (sumFin_map (fun t => t * y j) (Rat.zero_mul _) (fun x y => Rat.add_mul x y _) _).symm
    rw [h2, ha, Rat.mul_zero]


private lemma fin2_forall {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i := by
  intro ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1

private lemma fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i := by
  intro ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

private lemma fin4_forall {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin 4, P i := by
  intro ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3


-- ============================================================================
-- Section 4: Concrete Positive & Negative Witnesses (Parts 4 & 5)
-- ============================================================================

-- Helper Rat order lemmas

private lemma rat_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c := by
  have hle : a ≤ c := Rat.le_trans (Rat.le_iff_lt_or_eq.mpr (Or.inl h1)) (Rat.le_iff_lt_or_eq.mpr (Or.inl h2))
  rcases Rat.le_iff_lt_or_eq.mp hle with hlt | heq
  · exact hlt
  · subst heq
    have hba : b ≤ a := Rat.le_iff_lt_or_eq.mpr (Or.inl h2)
    have hab : a ≤ b := Rat.le_iff_lt_or_eq.mpr (Or.inl h1)
    have heq' : a = b := Rat.le_antisymm hab hba
    subst heq'; exact False.elim (Rat.lt_irrefl h1)

private lemma rat_lt_trichotomy (a b : Rat) : a < b ∨ a = b ∨ b < a := by
  rcases @Rat.le_total a b with hab | hba
  · rcases Rat.le_iff_lt_or_eq.mp hab with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr (Or.inl heq)
  · rcases Rat.le_iff_lt_or_eq.mp hba with hlt | heq
    · exact Or.inr (Or.inr hlt)
    · exact Or.inr (Or.inl heq.symm)

private lemma rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases Rat.le_iff_lt_or_eq.mp h1 with hlt | heq
  · exact rat_lt_trans hlt h2
  · rw [heq]; exact h2

private lemma rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rcases Rat.le_iff_lt_or_eq.mp h2 with hlt | heq
  · exact rat_lt_trans h1 hlt
  · rw [← heq]; exact h1

private lemma rat_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private lemma rat_two_mul_half : (2 : Rat) * (1 / 2 : Rat) = 1 := by
  simp [Rat.div_def, Rat.mul_def, Rat.inv_def, Rat.normalize_eq]; decide

private lemma rat_half_mul_two : (1 / 2 : Rat) * (2 : Rat) = 1 := by
  rw [Rat.mul_comm]; exact rat_two_mul_half

private lemma rat_two_mul_neg_half : (2 : Rat) * (-1 / 2 : Rat) = -1 := by
  simp [Rat.div_def, Rat.mul_def, Rat.inv_def, Rat.normalize_eq]; decide

private lemma rat_zero_lt_two : (0 : Rat) < 2 := by decide

private lemma rat_zero_le_two : (0 : Rat) ≤ 2 := by decide

private lemma rat_zero_lt_half : (0 : Rat) < (1 / 2 : Rat) := by
  simp [Rat.div_def, Rat.mul_def, Rat.inv_def, Rat.normalize_eq]; decide

private lemma rat_two_eq_one_add_one : (2 : Rat) = 1 + 1 := by
  simp [Rat.add_def, Rat.normalize_eq]

private lemma rat_le_of_lt {a b : Rat} (h : a < b) : a ≤ b := Rat.le_iff_lt_or_eq.mpr (Or.inl h)

private lemma rat_add_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h1 : a + 0 < a + b := Rat.add_lt_add_left.mpr hb
  rw [Rat.add_zero] at h1
  exact rat_lt_trans ha h1

private lemma rat_add_nonneg_pos {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rcases Rat.le_iff_lt_or_eq.mp ha with hlt | heq
  · exact rat_add_pos hlt hb
  · rw [← heq, Rat.zero_add]; exact hb

private lemma rat_add_pos_nonneg {a b : Rat} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  rw [Rat.add_comm]; exact rat_add_nonneg_pos hb ha

private lemma rat_add_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  rcases Rat.le_iff_lt_or_eq.mp ha with hlt | heq
  · exact rat_le_of_lt (rat_add_pos_nonneg hlt hb)
  · rw [← heq, Rat.zero_add]; exact hb

private lemma rat_neg_pos_of_neg {a : Rat} (ha : a < 0) : 0 < -a := by
  have h := Rat.add_lt_add_left (c := -a).mpr ha
  rw [Rat.neg_add_cancel, Rat.add_zero] at h
  exact h

private lemma rat_neg_of_pos {a : Rat} (ha : 0 < a) : -a < 0 := by
  have h := Rat.add_lt_add_left (c := -a).mpr ha
  rw [Rat.add_zero, Rat.neg_add_cancel] at h
  exact h

private lemma rat_sub_pos_iff {a b : Rat} : 0 < b - a ↔ a < b := by
  constructor
  · intro h
    have h1 := Rat.add_lt_add_left (c := a).mpr h
    rw [Rat.add_zero, Rat.sub_eq_add_neg, Rat.add_comm b (-a), ← Rat.add_assoc,
        Rat.add_comm a (-a), Rat.neg_add_cancel, Rat.zero_add] at h1
    exact h1
  · intro h
    have h1 := Rat.add_lt_add_left (c := -a).mpr h
    rw [Rat.neg_add_cancel, Rat.add_comm (-a) b, ← Rat.sub_eq_add_neg] at h1
    exact h1

private lemma rat_mul_pos_of_neg {a b : Rat} (ha : a < 0) (hb : b < 0) : 0 < a * b := by
  have h := Rat.mul_pos (rat_neg_pos_of_neg ha) (rat_neg_pos_of_neg hb)
  rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h
  exact h

private lemma rat_sq_pos {a : Rat} (ha : a ≠ 0) : 0 < a * a := by
  rcases rat_lt_trichotomy a 0 with hlt | heq | hgt
  · exact rat_mul_pos_of_neg hlt hlt
  · exact False.elim (ha heq)
  · exact Rat.mul_pos hgt hgt

private lemma rat_sq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases ha : a = 0
  · subst ha; rw [Rat.zero_mul]; exact Rat.le_refl
  · exact rat_le_of_lt (rat_sq_pos ha)

private lemma rat_mul_lt_mul_of_pos_left {a b c : Rat} (ha : 0 < a) (hbc : b < c) : a * b < a * c := by
  have h1 : 0 < c - b := rat_sub_pos_iff.mpr hbc
  have h2 : 0 < a * (c - b) := Rat.mul_pos ha h1
  rw [rat_mul_sub] at h2
  exact rat_sub_pos_iff.mp h2

private lemma rat_mul_lt_mul_of_pos_right {a b c : Rat} (hc : 0 < c) (hab : a < b) : a * c < b * c := by
  rw [Rat.mul_comm a c, Rat.mul_comm b c]
  exact rat_mul_lt_mul_of_pos_left hc hab

private lemma rat_mul_le_mul_of_nonneg_left {a b c : Rat} (ha : 0 ≤ a) (hbc : b ≤ c) : a * b ≤ a * c := by
  rcases Rat.le_iff_lt_or_eq.mp ha with ha' | ha0
  · rcases Rat.le_iff_lt_or_eq.mp hbc with hbc' | hbc0
    · exact rat_le_of_lt (rat_mul_lt_mul_of_pos_left ha' hbc')
    · rw [hbc0]; exact Rat.le_refl
  · rw [← ha0, Rat.zero_mul, Rat.zero_mul]; exact Rat.le_refl

private lemma rat_lt_of_sq_lt_sq {a b : Rat} (ha : 0 < a) (hb : 0 < b) (hsq : a * a < b * b) : a < b := by
  rcases rat_lt_trichotomy a b with hlt | heq | hgt
  · exact hlt
  · subst heq; exact False.elim (Rat.lt_irrefl hsq)
  · have h1 : b * b < b * a := rat_mul_lt_mul_of_pos_left hb hgt
    have h2 : b * a < a * a := rat_mul_lt_mul_of_pos_right ha hgt
    exact False.elim (Rat.lt_irrefl (rat_lt_trans hsq (rat_lt_trans h1 h2)))

private lemma rat_sq_lt_sq_of_lt {a b : Rat} (ha : 0 < a) (hab : a < b) : a * a < b * b := by
  have hb : 0 < b := rat_lt_trans ha hab
  exact rat_lt_trans (rat_mul_lt_mul_of_pos_left ha hab) (rat_mul_lt_mul_of_pos_right hb hab)

-- ============================================================================
-- Part 4: Concrete Positive Witness (Elliptic Weight-1 H1 ⊕ H1 over Q)
-- ============================================================================

private abbrev ratOrderedField : OrderedFieldS where
  E := Rat
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := (·⁻¹)
  lt := (· < ·)
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  add_left_neg := Rat.neg_add_cancel
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  one_mul := Rat.one_mul
  left_distrib := Rat.mul_add
  one_ne_zero := by decide
  mul_inv_cancel := Rat.mul_inv_cancel
  lt_irrefl := fun _ => Rat.lt_irrefl
  lt_trans := fun _ _ _ => rat_lt_trans
  lt_trichotomy := rat_lt_trichotomy
  add_lt_add_left := fun _ _ _ h => Rat.add_lt_add_left.mpr h
  mul_pos := fun _ _ ha hb => Rat.mul_pos ha hb

private abbrev cQ (a b : Rat) : ComplexK ratOrderedField := ⟨a, b⟩

private lemma rat_neg_half_eq : -(1 / 2 : Rat) = (-1 / 2 : Rat) := by
  simp [Rat.div_def, Rat.mul_def, Rat.inv_def, Rat.normalize_eq]; decide

private lemma rat_neg_neg_half : -(-1 / 2 : Rat) = (1 / 2 : Rat) := by
  rw [← rat_neg_half_eq, Rat.neg_neg]

private lemma rat_cancel_ab1 (a b : Rat) : -a + -b + (b + a) = 0 := by
  rw [Rat.add_assoc, ← Rat.add_assoc (-b) b a, Rat.neg_add_cancel, Rat.zero_add, Rat.neg_add_cancel]

private lemma rat_cancel_ab2 (a b : Rat) : -a + b + (-b + a) = 0 := by
  rw [Rat.add_assoc, ← Rat.add_assoc b (-b) a, Rat.add_comm b (-b), Rat.neg_add_cancel,
      Rat.zero_add, Rat.neg_add_cancel]

private lemma rat_cancel_ab3 (a b : Rat) : a + b + (-b + -a) = 0 := by
  rw [Rat.add_assoc, ← Rat.add_assoc b (-b) (-a), Rat.add_comm b (-b), Rat.neg_add_cancel,
      Rat.zero_add, Rat.add_comm, Rat.neg_add_cancel]

private lemma rat_cancel_ab4 (a b : Rat) : a + -b + (b + -a) = 0 := by
  rw [Rat.add_assoc, ← Rat.add_assoc (-b) b (-a), Rat.neg_add_cancel,
      Rat.zero_add, Rat.add_comm, Rat.neg_add_cancel]

private lemma rat_cancel_aa1 (a : Rat) : a + -a + (-a + a) = 0 := by
  rw [Rat.add_comm a (-a), Rat.neg_add_cancel, Rat.zero_add]

private lemma rat_mul_den_eq_num (q : Rat) : q * (q.den : Rat) = (q.num : Rat) := by
  rw [Rat.mul_def]
  change Rat.normalize (q.num * (q.den : Int)) (q.den * 1) (Nat.mul_ne_zero q.den_nz (by decide)) = (q.num : Rat)
  rw [Rat.normalize_eq (Nat.mul_ne_zero q.den_nz (by decide))]
  have hdiv : (q.num * (q.den : Int)).natAbs.gcd q.den = q.den := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.gcd_eq_right (Nat.dvd_mul_left q.den q.num.natAbs)
  apply Rat.ext
  · dsimp only; rw [Nat.mul_one, hdiv, Int.mul_ediv_cancel _ (Int.ofNat_ne_zero.mpr q.den_nz)]; rfl
  · dsimp only; rw [Nat.mul_one, hdiv, Nat.div_self (Nat.pos_of_ne_zero q.den_nz)]; rfl

private lemma ratCastF_rat_eq (q : Rat) : ratCastF ratOrderedField q = q := by
  have hnat : ∀ n : Nat, natCastF ratOrderedField n = (n : Rat) := by
    intro n; induction n with
    | zero => rfl
    | succ k ih =>
      dsimp only [natCastF]
      rw [ih]; exact (Rat.natCast_add k 1).symm
  have hint : ∀ z : Int, intCastF ratOrderedField z = (z : Rat) := by
    intro z; cases z with
    | ofNat n => dsimp only [intCastF]; rw [hnat]; rfl
    | negSucc n =>
      dsimp only [intCastF]
      rw [hnat]
      have h1 : -((n + 1 : Nat) : Rat) = (Int.negSucc n : Rat) := by
        have h2 : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
        rw [h2, Rat.intCast_neg]; rfl
      exact h1
  dsimp only [ratCastF]
  rw [hint, hnat]
  have hdnz : (q.den : Rat) ≠ 0 := by
    intro h
    have hnum := congrArg Rat.num h
    exact q.den_nz (Int.ofNat.inj hnum)
  calc (q.num : Rat) * (q.den : Rat)⁻¹
      = (q * (q.den : Rat)) * (q.den : Rat)⁻¹ := by rw [rat_mul_den_eq_num]
    _ = q * ((q.den : Rat) * (q.den : Rat)⁻¹) := Rat.mul_assoc _ _ _
    _ = q * 1 := by rw [Rat.mul_inv_cancel _ hdnz]
    _ = q := Rat.mul_one q

private def P1_mat (p : Fin 2) : MatC ratOrderedField 2 2 :=
  if p.val = 0 then
    fun i j =>
      if i.val = 0 ∧ j.val = 0 then cQ (1 / 2) 0
      else if i.val = 0 ∧ j.val = 1 then cQ 0 (-1 / 2)
      else if i.val = 1 ∧ j.val = 0 then cQ 0 (1 / 2)
      else cQ (1 / 2) 0
  else
    fun i j =>
      if i.val = 0 ∧ j.val = 0 then cQ (1 / 2) 0
      else if i.val = 0 ∧ j.val = 1 then cQ 0 (1 / 2)
      else if i.val = 1 ∧ j.val = 0 then cQ 0 (-1 / 2)
      else cQ (1 / 2) 0

private def H1_elliptic : PureHodgeStructure ratOrderedField 2 1 where
  P := P1_mat
  idem := by
    refine fin2_forall ?_ ?_ <;> (funext i j; revert j; refine fin2_forall ?_ ?_ <;> (revert i; refine fin2_forall ?_ ?_ <;> (apply cExt ratOrderedField <;> (dsimp [matCMul, sumFin, P1_mat, cAdd, cMul, cZero, cQ]; first | rfl | (simp [Rat.div_def, Rat.add_def, Rat.mul_def, Rat.inv_def, Rat.normalize_eq] <;> decide)))))
  orth := by
    intro ⟨p, hp⟩ ⟨p', hp'⟩ hne; funext i j
    match p, hp, p', hp' with
    | 0, _, 0, _ | 1, _, 1, _ => exact False.elim (hne rfl)
    | 0, _, 1, _ | 1, _, 0, _ =>
      revert j; refine fin2_forall ?_ ?_ <;> (revert i; refine fin2_forall ?_ ?_ <;> (apply cExt ratOrderedField <;> (dsimp [matCMul, matCZero, sumFin, P1_mat, cAdd, cMul, cZero, cQ]; first | rfl | (simp [Rat.div_def, Rat.add_def, Rat.mul_def, Rat.inv_def, Rat.normalize_eq] <;> decide))))
  complete := by
    funext i j; revert j; refine fin2_forall ?_ ?_ <;> (revert i; refine fin2_forall ?_ ?_ <;> (apply cExt ratOrderedField <;> (dsimp [matCAdd, matCId, matCZero, sumFin, P1_mat, cAdd, cZero, cOne, cQ]; first | rfl | (simp [Rat.div_def, Rat.add_def, Rat.mul_def, Rat.inv_def, Rat.normalize_eq] <;> decide))))
  conj_symm := by
    refine fin2_forall ?_ ?_ <;> (funext i j; revert j; refine fin2_forall ?_ ?_ <;> (revert i; refine fin2_forall ?_ ?_ <;> (apply cExt ratOrderedField <;> (dsimp [matCConj, P1_mat, cConj, cQ] <;> first | rfl | exact rat_neg_half_eq | exact rat_neg_neg_half))))

private def Q1_elliptic : MatQ 2 2 :=
  fun i j => if i.val = 0 ∧ j.val = 1 then -1 else if i.val = 1 ∧ j.val = 0 then 1 else 0

private lemma Q1_is_polarization : IsPolarization H1_elliptic Q1_elliptic := by
  have hQ00 : cOfRat ratOrderedField (Q1_elliptic 0 0) = cZero ratOrderedField :=
    cExt ratOrderedField (by dsimp only [cOfRat, cZero]; rw [ratCastF_rat_eq]; rfl) rfl
  have hQ01 : cOfRat ratOrderedField (Q1_elliptic 0 1) = cQ (-1) 0 :=
    cExt ratOrderedField (by dsimp only [cOfRat, cQ]; rw [ratCastF_rat_eq]; rfl) rfl
  have hQ10 : cOfRat ratOrderedField (Q1_elliptic 1 0) = cOne ratOrderedField :=
    cExt ratOrderedField (by dsimp only [cOfRat, cOne]; rw [ratCastF_rat_eq]; rfl) rfl
  have hQ11 : cOfRat ratOrderedField (Q1_elliptic 1 1) = cZero ratOrderedField :=
    cExt ratOrderedField (by dsimp only [cOfRat, cZero]; rw [ratCastF_rat_eq]; rfl) rfl
  have hbil : ∀ u v : VecC ratOrderedField 2,
      bilinearC ratOrderedField (matQToC ratOrderedField Q1_elliptic) u v =
      cAdd ratOrderedField
        (cMul ratOrderedField (u 0) (cMul ratOrderedField (cQ (-1) 0) (v 1)))
        (cMul ratOrderedField (u 1) (v 0)) := by
    intro u v
    dsimp only [bilinearC, sumFin, matQToC]
    change cAdd ratOrderedField
      (cAdd ratOrderedField (cZero ratOrderedField)
        (cMul ratOrderedField (u 0)
          (cAdd ratOrderedField (cAdd ratOrderedField (cZero ratOrderedField)
            (cMul ratOrderedField (cOfRat ratOrderedField (Q1_elliptic 0 0)) (v 0)))
            (cMul ratOrderedField (cOfRat ratOrderedField (Q1_elliptic 0 1)) (v 1)))))
      (cMul ratOrderedField (u 1)
        (cAdd ratOrderedField (cAdd ratOrderedField (cZero ratOrderedField)
          (cMul ratOrderedField (cOfRat ratOrderedField (Q1_elliptic 1 0)) (v 0)))
          (cMul ratOrderedField (cOfRat ratOrderedField (Q1_elliptic 1 1)) (v 1)))) = _
    rw [hQ00, hQ01, hQ10, hQ11]
    simp only [cZero_add, cZero_mul, cAdd_zero, cOne_mul]
  have hP0_eig : ∀ u : VecC ratOrderedField 2,
      matCVec ratOrderedField (H1_elliptic.P 0) u = u →
      u 0 = cQ (u 1).im (-(u 1).re) := by
    intro u hu
    have h0 := congrFun hu 0
    have h0re := congrArg ComplexK.re h0
    have h0im := congrArg ComplexK.im h0
    dsimp only [matCVec, sumFin, H1_elliptic, P1_mat, cAdd, cMul, cZero, cQ] at h0re h0im
    have hre : (u 0).re = (u 1).im := by
      rw [← rat_neg_half_eq] at h0re
      have h1 : (1 / 2 : Rat) * (u 0).re + (1 / 2 : Rat) * (u 1).im = (u 0).re := by
        simpa [Rat.zero_add, Rat.add_zero, Rat.zero_mul, Rat.mul_zero, Rat.neg_zero,
               Rat.neg_mul, Rat.neg_neg] using h0re
      have h2 := congrArg (2 * ·) h1
      rw [Rat.mul_add, ← Rat.mul_assoc, ← Rat.mul_assoc, rat_two_mul_half, Rat.one_mul, Rat.one_mul] at h2
      have h3 := congrArg (· + -(u 0).re) h2
      rw [Rat.add_comm ((u 0).re) ((u 1).im), Rat.add_assoc, Rat.add_comm ((u 0).re) (-(u 0).re),
          Rat.neg_add_cancel, Rat.add_zero] at h3
      have h2x : (2 : Rat) * (u 0).re + -(u 0).re = (u 0).re := by
        rw [rat_two_eq_one_add_one, Rat.add_mul, Rat.one_mul, Rat.add_assoc,
            Rat.add_comm ((u 0).re) (-(u 0).re), Rat.neg_add_cancel, Rat.add_zero]
      rw [h2x] at h3; exact h3.symm
    have him : (u 0).im = -(u 1).re := by
      have h1 : (1 / 2 : Rat) * (u 0).im + (-1 / 2 : Rat) * (u 1).re = (u 0).im := by
        simpa [Rat.zero_add, Rat.add_zero, Rat.zero_mul, Rat.mul_zero, Rat.neg_zero] using h0im
      have h2 := congrArg (2 * ·) h1
      rw [Rat.mul_add, ← Rat.mul_assoc, ← Rat.mul_assoc, rat_two_mul_half, rat_two_mul_neg_half,
          Rat.one_mul, Rat.neg_mul, Rat.one_mul] at h2
      have h3 := congrArg (· + -(u 0).im) h2
      rw [Rat.add_comm ((u 0).im) (-(u 1).re), Rat.add_assoc, Rat.add_comm ((u 0).im) (-(u 0).im),
          Rat.neg_add_cancel, Rat.add_zero] at h3
      have h2x : (2 : Rat) * (u 0).im + -(u 0).im = (u 0).im := by
        rw [rat_two_eq_one_add_one, Rat.add_mul, Rat.one_mul, Rat.add_assoc,
            Rat.add_comm ((u 0).im) (-(u 0).im), Rat.neg_add_cancel, Rat.add_zero]
      rw [h2x] at h3; exact h3.symm
    exact cExt ratOrderedField hre him
  have hP1_eig : ∀ u : VecC ratOrderedField 2,
      matCVec ratOrderedField (H1_elliptic.P 1) u = u →
      u 0 = cQ (-(u 1).im) (u 1).re := by
    intro u hu
    have h0 := congrFun hu 0
    have h0re := congrArg ComplexK.re h0
    have h0im := congrArg ComplexK.im h0
    dsimp only [matCVec, sumFin, H1_elliptic, P1_mat, cAdd, cMul, cZero, cQ] at h0re h0im
    have hre : (u 0).re = -(u 1).im := by
      have h1 : (1 / 2 : Rat) * (u 0).re + -((1 / 2 : Rat) * (u 1).im) = (u 0).re := by
        simpa [Rat.zero_add, Rat.add_zero, Rat.zero_mul, Rat.mul_zero, Rat.neg_zero] using h0re
      have h2 := congrArg (2 * ·) h1
      rw [Rat.mul_add, Rat.mul_neg, ← Rat.mul_assoc, ← Rat.mul_assoc, rat_two_mul_half, Rat.one_mul, Rat.one_mul] at h2
      have h3 := congrArg (· + -(u 0).re) h2
      rw [Rat.add_comm ((u 0).re) (-(u 1).im), Rat.add_assoc, Rat.add_comm ((u 0).re) (-(u 0).re),
          Rat.neg_add_cancel, Rat.add_zero] at h3
      have h2x : (2 : Rat) * (u 0).re + -(u 0).re = (u 0).re := by
        rw [rat_two_eq_one_add_one, Rat.add_mul, Rat.one_mul, Rat.add_assoc,
            Rat.add_comm ((u 0).re) (-(u 0).re), Rat.neg_add_cancel, Rat.add_zero]
      rw [h2x] at h3; exact h3.symm
    have him : (u 0).im = (u 1).re := by
      have h1 : (1 / 2 : Rat) * (u 0).im + (1 / 2 : Rat) * (u 1).re = (u 0).im := by
        simpa [Rat.zero_add, Rat.add_zero, Rat.zero_mul, Rat.mul_zero, Rat.neg_zero] using h0im
      have h2 := congrArg (2 * ·) h1
      rw [Rat.mul_add, ← Rat.mul_assoc, ← Rat.mul_assoc, rat_two_mul_half, Rat.one_mul, Rat.one_mul] at h2
      have h3 := congrArg (· + -(u 0).im) h2
      rw [Rat.add_comm ((u 0).im) ((u 1).re), Rat.add_assoc, Rat.add_comm ((u 0).im) (-(u 0).im),
          Rat.neg_add_cancel, Rat.add_zero] at h3
      have h2x : (2 : Rat) * (u 0).im + -(u 0).im = (u 0).im := by
        rw [rat_two_eq_one_add_one, Rat.add_mul, Rat.one_mul, Rat.add_assoc,
            Rat.add_comm ((u 0).im) (-(u 0).im), Rat.neg_add_cancel, Rat.add_zero]
      rw [h2x] at h3; exact h3.symm
    exact cExt ratOrderedField hre him
  refine ⟨?_, ?_, ?_⟩
  · -- symm
    refine fin2_forall ?_ ?_ <;> refine fin2_forall ?_ ?_ <;>
      (dsimp [Q1_elliptic, signPowQ]; first | rfl | simp [Rat.mul_def, Rat.normalize_eq])
  · -- hr1
    intro ⟨p, hp⟩ ⟨p', hp'⟩ hne u v hu hv
    rw [hbil]
    match p, hp, p', hp' with
    | 0, _, 0, _ =>
      have hu0 := hP0_eig u hu
      have hv0 := hP0_eig v hv
      rw [hu0, hv0]
      apply cExt ratOrderedField <;> dsimp only [cAdd, cMul, cZero, cQ]
      · simp only [Rat.zero_mul, Rat.neg_zero, Rat.add_zero, Rat.neg_mul, Rat.mul_neg, Rat.one_mul, Rat.neg_neg]
        rw [Rat.mul_comm (u 1).im (v 1).re, Rat.mul_comm (u 1).re (v 1).im]
        exact rat_cancel_ab1 _ _
      · simp only [Rat.zero_mul, Rat.neg_zero, Rat.add_zero, Rat.neg_mul, Rat.mul_neg, Rat.one_mul, Rat.neg_neg]
        exact rat_cancel_ab2 _ _
    | 0, _, 1, _ => exact False.elim (hne rfl)
    | 1, _, 0, _ => exact False.elim (hne rfl)
    | 1, _, 1, _ =>
      have hu0 := hP1_eig u hu
      have hv0 := hP1_eig v hv
      rw [hu0, hv0]
      apply cExt ratOrderedField <;> dsimp only [cAdd, cMul, cZero, cQ]
      · simp only [Rat.zero_mul, Rat.neg_zero, Rat.add_zero, Rat.neg_mul, Rat.mul_neg, Rat.one_mul, Rat.neg_neg]
        rw [Rat.mul_comm (u 1).im (v 1).re, Rat.mul_comm (u 1).re (v 1).im]
        exact rat_cancel_ab3 _ _
      · simp only [Rat.zero_mul, Rat.neg_zero, Rat.add_zero, Rat.neg_mul, Rat.mul_neg, Rat.one_mul, Rat.neg_neg]
        exact rat_cancel_ab4 _ _
  · -- hr2
    have hi0 : iPowZ ratOrderedField (2 * (0 : Int) - 1) = cQ 0 (-1) :=
      cExt ratOrderedField Rat.neg_zero rfl
    have hi1 : iPowZ ratOrderedField (2 * (1 : Int) - 1) = cQ 0 1 := rfl
    intro ⟨p, hp⟩ v hv hvne
    rw [hbil]
    match p, hp with
    | 0, _ =>
      have hv0 := hP0_eig v hv
      have hv1ne : (v 1).re ≠ 0 ∨ (v 1).im ≠ 0 := by
        apply Classical.byContradiction; intro h0
        apply hvne; funext i
        have hre0 : (v 1).re = 0 := by apply Classical.byContradiction; intro h; exact h0 (Or.inl h)
        have him0 : (v 1).im = 0 := by apply Classical.byContradiction; intro h; exact h0 (Or.inr h)
        revert i; refine fin2_forall ?_ ?_
        · rw [hv0, hre0, him0]; exact cExt ratOrderedField rfl Rat.neg_zero
        · exact cExt ratOrderedField hre0 him0
      have hpos : (0 : Rat) < ((v 1).re * (v 1).re + (v 1).im * (v 1).im) +
          ((v 1).re * (v 1).re + (v 1).im * (v 1).im) := by
        have hsum : (0 : Rat) < (v 1).re * (v 1).re + (v 1).im * (v 1).im := by
          rcases hv1ne with h1 | h2
          · exact rat_add_pos_nonneg (rat_sq_pos h1) (rat_sq_nonneg _)
          · exact rat_add_nonneg_pos (rat_sq_nonneg _) (rat_sq_pos h2)
        exact rat_add_pos hsum hsum
      have hcalc : cMul ratOrderedField (iPowZ ratOrderedField (2 * (0 : Int) - 1))
          (cAdd ratOrderedField
            (cMul ratOrderedField (v 0) (cMul ratOrderedField (cQ (-1) 0) (vecCConj ratOrderedField v 1)))
            (cMul ratOrderedField (v 1) (vecCConj ratOrderedField v 0))) =
          cQ (((v 1).re * (v 1).re + (v 1).im * (v 1).im) +
              ((v 1).re * (v 1).re + (v 1).im * (v 1).im)) 0 := by
        dsimp only [vecCConj]; rw [hi0, hv0]
        apply cExt ratOrderedField <;>
          dsimp only [cAdd, cMul, cConj, cQ]
        · simp only [Rat.zero_mul, Rat.add_zero, Rat.zero_add,
                     Rat.neg_mul, Rat.mul_neg, Rat.one_mul, Rat.neg_neg, Rat.neg_add]
          rw [Rat.add_comm ((v 1).im * (v 1).im) ((v 1).re * (v 1).re)]
        · simp only [Rat.zero_mul, Rat.add_zero, Rat.zero_add,
                     Rat.neg_mul, Rat.mul_neg, Rat.one_mul, Rat.neg_neg]
          rw [Rat.mul_comm (v 1).im (v 1).re, Rat.neg_add_cancel, Rat.zero_add,
              Rat.add_comm, Rat.neg_add_cancel, Rat.neg_zero]
      change (0 : Rat) < (cMul ratOrderedField (iPowZ ratOrderedField (2 * (0 : Int) - 1)) _).re ∧
             (cMul ratOrderedField (iPowZ ratOrderedField (2 * (0 : Int) - 1)) _).im = 0
      rw [hcalc]; exact ⟨hpos, rfl⟩
    | 1, _ =>
      have hv0 := hP1_eig v hv
      have hv1ne : (v 1).re ≠ 0 ∨ (v 1).im ≠ 0 := by
        apply Classical.byContradiction; intro h0
        apply hvne; funext i
        have hre0 : (v 1).re = 0 := by apply Classical.byContradiction; intro h; exact h0 (Or.inl h)
        have him0 : (v 1).im = 0 := by apply Classical.byContradiction; intro h; exact h0 (Or.inr h)
        revert i; refine fin2_forall ?_ ?_
        · rw [hv0, hre0, him0]; exact cExt ratOrderedField Rat.neg_zero rfl
        · exact cExt ratOrderedField hre0 him0
      have hpos : (0 : Rat) < ((v 1).re * (v 1).re + (v 1).im * (v 1).im) +
          ((v 1).re * (v 1).re + (v 1).im * (v 1).im) := by
        have hsum : (0 : Rat) < (v 1).re * (v 1).re + (v 1).im * (v 1).im := by
          rcases hv1ne with h1 | h2
          · exact rat_add_pos_nonneg (rat_sq_pos h1) (rat_sq_nonneg _)
          · exact rat_add_nonneg_pos (rat_sq_nonneg _) (rat_sq_pos h2)
        exact rat_add_pos hsum hsum
      have hcalc : cMul ratOrderedField (iPowZ ratOrderedField (2 * (1 : Int) - 1))
          (cAdd ratOrderedField
            (cMul ratOrderedField (v 0) (cMul ratOrderedField (cQ (-1) 0) (vecCConj ratOrderedField v 1)))
            (cMul ratOrderedField (v 1) (vecCConj ratOrderedField v 0))) =
          cQ (((v 1).re * (v 1).re + (v 1).im * (v 1).im) +
              ((v 1).re * (v 1).re + (v 1).im * (v 1).im)) 0 := by
        dsimp only [vecCConj]; rw [hi1, hv0]
        apply cExt ratOrderedField <;>
          dsimp only [cAdd, cMul, cConj, cQ]
        · simp only [Rat.zero_mul, Rat.add_zero, Rat.zero_add,
                     Rat.neg_mul, Rat.mul_neg, Rat.one_mul, Rat.neg_neg, Rat.neg_add]
          rw [Rat.add_comm ((v 1).im * (v 1).im) ((v 1).re * (v 1).re)]
        · simp only [Rat.zero_mul, Rat.add_zero, Rat.zero_add,
                     Rat.neg_mul, Rat.mul_neg, Rat.one_mul, Rat.neg_neg]
          rw [Rat.mul_comm (v 1).im (v 1).re]
          exact rat_cancel_aa1 _
      change (0 : Rat) < (cMul ratOrderedField (iPowZ ratOrderedField (2 * (1 : Int) - 1)) _).re ∧
             (cMul ratOrderedField (iPowZ ratOrderedField (2 * (1 : Int) - 1)) _).im = 0
      rw [hcalc]; exact ⟨hpos, rfl⟩

-- 4-dimensional direct sum H4 = H1 ⊕ H1
private def P4_mat (p : Fin 2) : MatC ratOrderedField 4 4 :=
  fun i j =>
    if hi : i.val < 2 then
      if hj : j.val < 2 then P1_mat p ⟨i.val, hi⟩ ⟨j.val, hj⟩ else cZero ratOrderedField
    else
      if hj : j.val < 2 then cZero ratOrderedField
      else P1_mat p ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩

private lemma fin4_val2 : ((2 : Fin 4) : Nat) = 2 := rfl
private lemma fin4_val3 : ((3 : Fin 4) : Nat) = 3 := rfl

private lemma P4_mul_eq (p p' : Fin 2) :
    matCMul ratOrderedField (P4_mat p) (P4_mat p') =
    fun i j =>
      if hi : i.val < 2 then
        if hj : j.val < 2 then matCMul ratOrderedField (P1_mat p) (P1_mat p') ⟨i.val, hi⟩ ⟨j.val, hj⟩
        else cZero ratOrderedField
      else
        if hj : j.val < 2 then cZero ratOrderedField
        else matCMul ratOrderedField (P1_mat p) (P1_mat p') ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩ := by
  funext i j
  dsimp only [matCMul, sumFin]
  by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2 <;>
    simp [hi, hj, P4_mat, fin4_val3,
          cZero_mul, cMul_zero, cAdd_zero, cZero_add]

private def H4_elliptic : PureHodgeStructure ratOrderedField 4 1 where
  P := P4_mat
  idem := by
    intro p; rw [P4_mul_eq]; funext i j
    by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2 <;> simp only [hi, hj, ↓reduceDIte, P4_mat]
    · exact congrFun (congrFun (H1_elliptic.idem p) ⟨i.val, hi⟩) ⟨j.val, hj⟩
    · exact congrFun (congrFun (H1_elliptic.idem p) ⟨i.val - 2, by omega⟩) ⟨j.val - 2, by omega⟩
  orth := by
    intro p p' hne; rw [P4_mul_eq]; funext i j
    by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2 <;> simp only [hi, hj, ↓reduceDIte, matCZero]
    · exact congrFun (congrFun (H1_elliptic.orth p p' hne) ⟨i.val, hi⟩) ⟨j.val, hj⟩
    · exact congrFun (congrFun (H1_elliptic.orth p p' hne) ⟨i.val - 2, by omega⟩) ⟨j.val - 2, by omega⟩
  complete := by
    funext i j
    have h1 := H1_elliptic.complete
    have h1_ij : ∀ a b : Fin 2, cAdd ratOrderedField (P1_mat 0 a b) (P1_mat 1 a b) = matCId ratOrderedField 2 a b := by
      intro a b
      have := congrFun (congrFun h1 a) b
      simpa [matCAdd, matCZero, sumFin, H1_elliptic, cZero_add] using this
    dsimp only [matCAdd, matCZero, sumFin]
    rw [cZero_add]
    by_cases hi : i.val < 2
    · by_cases hj : j.val < 2
      · simp only [hi, hj, ↓reduceDIte, P4_mat]
        change cAdd ratOrderedField (P1_mat 0 _ _) (P1_mat 1 _ _) = _
        rw [h1_ij]
        dsimp only [matCId]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (⟨i.val, hi⟩ : Fin 2) ≠ ⟨j.val, hj⟩ := by
            intro h; apply hij; apply Fin.ext; exact congrArg (fun x : Fin 2 => x.val) h
          simp [hij, hne]
      · simp only [hi, hj, ↓reduceDIte, P4_mat, cZero_add]
        dsimp only [matCId]
        have hij : i ≠ j := fun h => hj (h ▸ hi)
        simp [hij]
    · by_cases hj : j.val < 2
      · simp only [hi, hj, ↓reduceDIte, P4_mat, cZero_add]
        dsimp only [matCId]
        have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
        simp [hij]
      · simp only [hi, hj, ↓reduceDIte, P4_mat]
        change cAdd ratOrderedField (P1_mat 0 _ _) (P1_mat 1 _ _) = _
        rw [h1_ij]
        dsimp only [matCId]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (⟨i.val - 2, by omega⟩ : Fin 2) ≠ ⟨j.val - 2, by omega⟩ := by
            intro h; apply hij; apply Fin.ext
            have hv : i.val - 2 = j.val - 2 := congrArg Fin.val h
            omega
          simp [hij, hne]
  conj_symm := by
    intro p; funext i j
    have h1 := H1_elliptic.conj_symm p
    dsimp only [matCConj]
    by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2 <;>
      simp only [hi, hj, ↓reduceDIte, P4_mat, cConj_zero]
    · exact congrFun (congrFun h1 ⟨i.val, hi⟩) ⟨j.val, hj⟩
    · exact congrFun (congrFun h1 ⟨i.val - 2, by omega⟩) ⟨j.val - 2, by omega⟩

private def E4_piece (r : Fin 2) : MatQ 4 2 :=
  fun i j => if r.val = 0 then (if i.val = j.val then 1 else 0)
             else (if i.val = j.val + 2 then 1 else 0)

private def Pi4_piece (r : Fin 2) : MatQ 2 4 :=
  matQTranspose (E4_piece r)

private def L4_decomp : LefschetzDecomposition H4_elliptic 2 (fun _ => 2) (fun _ => H1_elliptic) where
  E := E4_piece
  Pi := Pi4_piece
  pi_e_self := by
    refine fin2_forall ?_ ?_ <;> (funext i j; revert j; refine fin2_forall ?_ ?_ <;> (revert i; refine fin2_forall ?_ ?_ <;> (dsimp [matQMul, matQId, sumFin, Pi4_piece, matQTranspose, E4_piece]; simp [fin4_val3, Rat.zero_add, Rat.add_zero])))
  pi_e_other := by
    intro ⟨r, hr⟩ ⟨s, hs⟩ hne; funext i j
    match r, hr, s, hs with
    | 0, _, 0, _ | 1, _, 1, _ => exact False.elim (hne rfl)
    | 0, _, 1, _ | 1, _, 0, _ =>
      revert j; refine fin2_forall ?_ ?_ <;> (revert i; refine fin2_forall ?_ ?_ <;> (dsimp [matQMul, matQZero, sumFin, Pi4_piece, matQTranspose, E4_piece]; simp [fin4_val3, Rat.add_zero]))
  sum_e_pi := by
    funext i j; revert j; refine fin4_forall ?_ ?_ ?_ ?_ <;> (revert i; refine fin4_forall ?_ ?_ ?_ ?_ <;> (dsimp [matQAdd, matQMul, matQId, matQZero, sumFin, Pi4_piece, matQTranspose, E4_piece]; simp [fin4_val3, Rat.zero_add, Rat.add_zero]))
  hodge_compat := by
    have h0 : cOfRat ratOrderedField 0 = cZero ratOrderedField :=
      cExt ratOrderedField (by dsimp only [cOfRat, cZero]; rw [ratCastF_rat_eq]) rfl
    have h1 : cOfRat ratOrderedField 1 = cOne ratOrderedField :=
      cExt ratOrderedField (by dsimp only [cOfRat, cOne]; rw [ratCastF_rat_eq]) rfl
    refine fin2_forall ?_ ?_ <;> intro p <;>
      (funext i j; revert j; refine fin2_forall ?_ ?_ <;> (revert i; refine fin4_forall ?_ ?_ ?_ ?_ <;>
        (dsimp [matCMul, matQToC, sumFin, H4_elliptic, H1_elliptic, P4_mat, E4_piece];
         simp [fin4_val3, h0, h1, cZero_mul, cMul_zero, cOne_mul, cMul_one, cZero_add, cAdd_zero])))

private def J4_diag : MatQ 4 2 :=
  fun i j => if i.val = j.val ∨ i.val = j.val + 2 then 1 else 0

private lemma J4_diag_substructure : IsHodgeSubstructure H4_elliptic H1_elliptic J4_diag where
  injective := by
    intro x hx
    funext i; revert i; refine fin2_forall ?_ ?_
    · have h0 := congrFun hx 0
      dsimp only [matQVec, sumFin, J4_diag, vecQZero] at h0 ⊢
      simpa [Rat.zero_add, Rat.add_zero, Rat.one_mul, Rat.zero_mul] using h0
    · have h1 := congrFun hx 1
      dsimp only [matQVec, sumFin, J4_diag, vecQZero] at h1 ⊢
      simpa [Rat.zero_add, Rat.add_zero, Rat.one_mul, Rat.zero_mul] using h1
  compat := by
    have h0 : cOfRat ratOrderedField 0 = cZero ratOrderedField :=
      cExt ratOrderedField (by dsimp only [cOfRat, cZero]; rw [ratCastF_rat_eq]) rfl
    have h1 : cOfRat ratOrderedField 1 = cOne ratOrderedField :=
      cExt ratOrderedField (by dsimp only [cOfRat, cOne]; rw [ratCastF_rat_eq]) rfl
    intro p; funext i j; revert j; refine fin2_forall ?_ ?_ <;> (revert i; refine fin4_forall ?_ ?_ ?_ ?_ <;>
      (dsimp [matCMul, matQToC, sumFin, H4_elliptic, H1_elliptic, P4_mat, J4_diag];
       simp [fin4_val3, h0, h1, cZero_mul, cMul_zero, cOne_mul, cMul_one, cZero_add, cAdd_zero]))

private theorem part4_positive_witness :
    ∃ (K : OrderedFieldS) (H : PureHodgeStructure K 4 1) (Q : MatQ 4 4)
      (W : PureHodgeStructure K 2 1) (J : MatQ 4 2),
      IsPolarization H Q ∧
      IsHodgeSubstructure H W J ∧
      IsPolarization W (matQMul (matQTranspose J) (matQMul Q J)) := by
  let Q4 := lefschetzPolarization L4_decomp (fun _ => Q1_elliptic)
  have hQ4 : IsPolarization H4_elliptic Q4 :=
    part1_lefschetz L4_decomp (fun _ => Q1_elliptic) (fun _ => Q1_is_polarization)
  exact ⟨ratOrderedField, H4_elliptic, Q4, H1_elliptic, J4_diag,
    hQ4, J4_diag_substructure, part2_substructure hQ4 J4_diag_substructure⟩

-- ============================================================================
-- Part 5: Concrete Negative Witness (Non-Polarizable Weight-2 over Q(sqrt 2))
-- ============================================================================

private lemma nat_sq_ne_two_sq : ∀ m n : Nat, m * m = 2 * (n * n) → m = 0 := by
  intro m
  refine Nat.strongRecOn m (fun m ih n heq => ?_)
  by_cases hm : m = 0
  · exact hm
  · have hm_even : m % 2 = 0 := by
      have hmod : (m * m) % 2 = 0 := by rw [heq]; omega
      rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
      · exact h0
      · rw [Nat.mul_mod, h1] at hmod; omega
    let k := m / 2
    have hmk : m = 2 * k := by omega
    have hn_eq : n * n = 2 * (k * k) := by
      rw [hmk] at heq
      have : 2 * k * (2 * k) = 2 * (2 * (k * k)) := by
        rw [Nat.mul_assoc, ← Nat.mul_assoc k 2 k, Nat.mul_comm k 2, Nat.mul_assoc]
      omega
    have hn_lt : n < m := by
      apply Classical.byContradiction; intro hge
      have hmn : m ≤ n := by omega
      have hsq : m * m ≤ n * n := Nat.mul_le_mul hmn hmn
      have hn0 : 0 < n * n := by
        have : 0 < m * m := Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hm)
        omega
      omega
    have hn0 : n = 0 := ih n hn_lt k hn_eq
    rw [hn0] at heq
    have : m * m = 0 := by omega
    rcases Nat.mul_eq_zero.mp this with h | h <;> exact h

private lemma rat_sq_ne_two_sq (a b : Rat) (hne : a ≠ 0 ∨ b ≠ 0) : a * a ≠ 2 * (b * b) := by
  intro heq
  let D : Rat := (a.den : Rat) * (b.den : Rat)
  have hmul := congrArg (fun x => x * (D * D)) heq
  have hL : a * a * (D * D) = (((a.num * (b.den : Int)) * (a.num * (b.den : Int)) : Int) : Rat) := by
    have h1 : a * D = ((a.num * (b.den : Int) : Int) : Rat) := by
      dsimp only [D]
      rw [← Rat.mul_assoc, rat_mul_den_eq_num a, Rat.intCast_mul]; rfl
    calc a * a * (D * D) = (a * D) * (a * D) := by
            rw [Rat.mul_assoc, ← Rat.mul_assoc a D D, Rat.mul_comm a D, Rat.mul_assoc D, ← Rat.mul_assoc, Rat.mul_comm D a]
      _ = ((a.num * (b.den : Int) : Int) : Rat) * ((a.num * (b.den : Int) : Int) : Rat) := by rw [h1]
      _ = _ := (Rat.intCast_mul _ _).symm
  have hR : 2 * (b * b) * (D * D) =
      ((2 * ((b.num * (a.den : Int)) * (b.num * (a.den : Int))) : Int) : Rat) := by
    have h1 : b * D = ((b.num * (a.den : Int) : Int) : Rat) := by
      dsimp only [D]
      rw [Rat.mul_comm (a.den : Rat) (b.den : Rat), ← Rat.mul_assoc, rat_mul_den_eq_num b, Rat.intCast_mul]; rfl
    calc 2 * (b * b) * (D * D) = 2 * ((b * D) * (b * D)) := by
            rw [Rat.mul_assoc, Rat.mul_assoc, ← Rat.mul_assoc b D D, Rat.mul_comm b D, Rat.mul_assoc D, ← Rat.mul_assoc b, Rat.mul_comm D b]
      _ = ((2 : Int) : Rat) * (((b.num * (a.den : Int) : Int) : Rat) * ((b.num * (a.den : Int) : Int) : Rat)) := by rw [h1]; rfl
      _ = ((2 : Int) : Rat) * (((b.num * (a.den : Int)) * (b.num * (a.den : Int)) : Int) : Rat) := by rw [← Rat.intCast_mul]
      _ = _ := (Rat.intCast_mul _ _).symm
  rw [hL, hR] at hmul
  have hint : (a.num * (b.den : Int)) * (a.num * (b.den : Int)) =
      2 * ((b.num * (a.den : Int)) * (b.num * (a.den : Int))) := congrArg Rat.num hmul
  have hnat : (a.num * (b.den : Int)).natAbs * (a.num * (b.den : Int)).natAbs =
      2 * ((b.num * (a.den : Int)).natAbs * (b.num * (a.den : Int)).natAbs) := by
    have h1 := congrArg Int.natAbs hint
    rw [Int.natAbs_mul (a.num * (b.den : Int)), Int.natAbs_mul 2,
        Int.natAbs_mul (b.num * (a.den : Int))] at h1
    exact h1
  have hm0 := nat_sq_ne_two_sq _ _ hnat
  have ha0 : a.num = 0 := by
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hm0
    rcases Nat.mul_eq_zero.mp hm0 with h1 | h2
    · exact Int.natAbs_eq_zero.mp h1
    · exact False.elim (b.den_nz h2)
  have hb0 : b.num = 0 := by
    rw [hm0, Nat.zero_mul] at hnat
    have hsq0 : (b.num * (a.den : Int)).natAbs * (b.num * (a.den : Int)).natAbs = 0 := by omega
    have hbn0 : (b.num * (a.den : Int)).natAbs = 0 := by
      rcases Nat.mul_eq_zero.mp hsq0 with h | h <;> exact h
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hbn0
    rcases Nat.mul_eq_zero.mp hbn0 with h1 | h2
    · exact Int.natAbs_eq_zero.mp h1
    · exact False.elim (a.den_nz h2)
  have ha_eq : a = 0 := by
    have hred := a.reduced; rw [ha0] at hred
    exact Rat.ext ha0 (by simpa [Nat.Coprime] using hred)
  have hb_eq : b = 0 := by
    have hred := b.reduced; rw [hb0] at hred
    exact Rat.ext hb0 (by simpa [Nat.Coprime] using hred)
  rcases hne with h | h
  · exact h ha_eq
  · exact h hb_eq

-- Positive cone for Q(sqrt 2): a + b*sqrt(2) > 0
private def posSqrt2 (a b : Rat) : Prop :=
  (0 ≤ a ∧ 0 ≤ b ∧ (0 < a ∨ 0 < b)) ∨
  (0 < a ∧ b < 0 ∧ 2 * (b * b) < a * a) ∨
  (a < 0 ∧ 0 < b ∧ a * a < 2 * (b * b))

private lemma posSqrt2_not_zero : ¬ posSqrt2 0 0 := by
  rintro (⟨_, _, h | h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩) <;> exact Rat.lt_irrefl h

private lemma posSqrt2_trich (a b : Rat) :
    posSqrt2 a b ∨ (a = 0 ∧ b = 0) ∨ posSqrt2 (-a) (-b) := by
  rcases rat_lt_trichotomy a 0 with ha_neg | ha_zero | ha_pos
  · rcases rat_lt_trichotomy b 0 with hb_neg | hb_zero | hb_pos
    · right; right; left
      exact ⟨rat_le_of_lt (rat_neg_pos_of_neg ha_neg), rat_le_of_lt (rat_neg_pos_of_neg hb_neg),
             Or.inl (rat_neg_pos_of_neg ha_neg)⟩
    · subst hb_zero; right; right; left
      exact ⟨rat_le_of_lt (rat_neg_pos_of_neg ha_neg), Rat.le_refl, Or.inl (rat_neg_pos_of_neg ha_neg)⟩
    · rcases rat_lt_trichotomy (a * a) (2 * (b * b)) with hlt | heq | hgt
      · left; right; right; exact ⟨ha_neg, hb_pos, hlt⟩
      · exact False.elim (rat_sq_ne_two_sq a b (Or.inl (fun h => by rw [h] at ha_neg; exact Rat.lt_irrefl ha_neg)) heq)
      · right; right; right; left
        refine ⟨rat_neg_pos_of_neg ha_neg, rat_neg_of_pos hb_pos, ?_⟩
        rw [Rat.neg_mul b (-b), Rat.mul_neg b b, Rat.neg_neg, Rat.neg_mul a (-a), Rat.mul_neg a a, Rat.neg_neg]
        exact hgt
  · subst ha_zero
    rcases rat_lt_trichotomy b 0 with hb_neg | hb_zero | hb_pos
    · right; right; left
      exact ⟨Rat.le_refl, rat_le_of_lt (rat_neg_pos_of_neg hb_neg), Or.inr (rat_neg_pos_of_neg hb_neg)⟩
    · subst hb_zero; right; left; exact ⟨rfl, rfl⟩
    · left; left; exact ⟨Rat.le_refl, rat_le_of_lt hb_pos, Or.inr hb_pos⟩
  · rcases rat_lt_trichotomy b 0 with hb_neg | hb_zero | hb_pos
    · rcases rat_lt_trichotomy (2 * (b * b)) (a * a) with hlt | heq | hgt
      · left; right; left; exact ⟨ha_pos, hb_neg, hlt⟩
      · exact False.elim (rat_sq_ne_two_sq a b (Or.inl (fun h => by rw [h] at ha_pos; exact Rat.lt_irrefl ha_pos)) heq.symm)
      · right; right; right; right
        refine ⟨rat_neg_of_pos ha_pos, rat_neg_pos_of_neg hb_neg, ?_⟩
        rw [Rat.neg_mul b (-b), Rat.mul_neg b b, Rat.neg_neg, Rat.neg_mul a (-a), Rat.mul_neg a a, Rat.neg_neg]
        exact hgt
    · subst hb_zero; left; left; exact ⟨rat_le_of_lt ha_pos, Rat.le_refl, Or.inl ha_pos⟩
    · left; left; exact ⟨rat_le_of_lt ha_pos, rat_le_of_lt hb_pos, Or.inl ha_pos⟩

private lemma rat_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]

private lemma rat_mul_sq_eq (c x : Rat) : c * c * (x * x) = (c * x) * (c * x) := by
  calc c * c * (x * x) = c * (c * (x * x)) := Rat.mul_assoc _ _ _
    _ = c * ((c * x) * x) := by rw [Rat.mul_assoc c x x]
    _ = c * (x * (c * x)) := by rw [Rat.mul_comm (c * x) x]
    _ = (c * x) * (c * x) := (Rat.mul_assoc c x (c * x)).symm

private lemma rat_mul2_sq_eq (c x : Rat) : c * c * (2 * (x * x)) = 2 * ((c * x) * (c * x)) := by
  calc c * c * (2 * (x * x)) = 2 * (c * c * (x * x)) := by
          rw [← Rat.mul_assoc, Rat.mul_comm (c * c) 2, Rat.mul_assoc]
    _ = 2 * ((c * x) * (c * x)) := by rw [rat_mul_sq_eq]

private lemma rat_sq_mul2_eq (x y : Rat) : (2 * x * y) * (2 * x * y) = (2 * (x * x)) * (2 * (y * y)) := by
  calc (2 * x * y) * (2 * x * y)
      = ((2 * x) * (2 * x)) * (y * y) := (rat_mul_sq_eq (2 * x) y).symm
    _ = (2 * (2 * (x * x))) * (y * y) := by
          rw [← rat_mul_sq_eq 2 x, Rat.mul_assoc 2 2 (x * x)]
    _ = (2 * (x * x)) * (2 * (y * y)) := by
          rw [Rat.mul_comm 2 (2 * (x * x)), Rat.mul_assoc]

private lemma rat_two_sq_add (x y : Rat) :
    2 * ((x + y) * (x + y)) = 2 * (x * x) + 2 * (2 * (x * y)) + 2 * (y * y) := by
  have hsq : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
    rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm y x]
    have h2x : x * y + x * y = 2 * (x * y) := by
      rw [rat_two_eq_one_add_one, Rat.add_mul, Rat.one_mul]
    rw [Rat.add_assoc, ← Rat.add_assoc (x * y) (x * y), h2x, ← Rat.add_assoc]
  rw [hsq, Rat.mul_add, Rat.mul_add]

private lemma rat_two_sq_add' (x y : Rat) :
    2 * ((x + y) * (x + y)) = 2 * (x * x) + 2 * (2 * x * y) + 2 * (y * y) := by
  rw [rat_two_sq_add, Rat.mul_assoc 2 x y]

private lemma rat_mul_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  have h := rat_mul_le_mul_of_nonneg_left ha hb
  rwa [Rat.mul_zero] at h

private lemma posSqrt2_add_pos_case {A B C D : Rat}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (h1 : 2 * (B * B) < A * A) (h2 : C * C < 2 * (D * D)) :
    posSqrt2 (A - C) (D - B) := by
  rcases rat_lt_trichotomy C A with hCA | hCA | hCA
  · have hu : 0 < A - C := rat_sub_pos_iff.mpr hCA
    rcases rat_lt_trichotomy B D with hBD | hBD | hBD
    · left; exact ⟨rat_le_of_lt hu, rat_le_of_lt (rat_sub_pos_iff.mpr hBD), Or.inl hu⟩
    · subst hBD; left
      have h0 : B - B = 0 := by rw [Rat.sub_eq_add_neg, Rat.add_comm, Rat.neg_add_cancel]
      rw [h0]; exact ⟨rat_le_of_lt hu, Rat.le_refl, Or.inl hu⟩
    · right; left
      refine ⟨hu, ?_, ?_⟩
      · have hpos : 0 < B - D := rat_sub_pos_iff.mpr hBD
        have hneg := rat_neg_of_pos hpos
        have heq : -(B - D) = D - B := by
          rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
        rw [heq] at hneg; exact hneg
      · -- Prove 2 * (D - B)^2 < (A - C)^2 by contradiction
        let u := A - C
        let v := B - D
        have hv : 0 < v := rat_sub_pos_iff.mpr hBD
        have hDB : (D - B) * (D - B) = v * v := by
          have heq : D - B = -v := (rat_neg_sub B D).symm
          rw [heq, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
        rw [hDB]
        rcases rat_lt_trichotomy (2 * (v * v)) (u * u) with hlt | heq | hgt
        · exact hlt
        · exact False.elim (rat_sq_ne_two_sq u v (Or.inl (fun h => by dsimp only [u] at h; rw [h] at hu; exact Rat.lt_irrefl hu)) heq.symm)
        · -- u^2 < 2 v^2 and C^2 < 2 D^2 => (u+C)^2 < 2(v+D)^2, i.e. A^2 < 2 B^2, contradiction!
          have huC_sq : (u * C) * (u * C) < (2 * v * D) * (2 * v * D) := by
            have hL : (u * C) * (u * C) = (u * u) * (C * C) := by
              rw [Rat.mul_assoc, ← Rat.mul_assoc C u C, Rat.mul_comm C u, Rat.mul_assoc u, ← Rat.mul_assoc]
            have hR : (2 * v * D) * (2 * v * D) = (2 * (v * v)) * (2 * (D * D)) := rat_sq_mul2_eq v D
            rw [hL, hR]
            have hstep1 := rat_mul_lt_mul_of_pos_right (Rat.mul_pos hC hC) hgt
            have hstep2 := rat_mul_lt_mul_of_pos_left (Rat.mul_pos (by decide : (0 : Rat) < 2) (Rat.mul_pos hv hv)) h2
            exact rat_lt_trans hstep1 hstep2
          have huC : u * C < 2 * v * D :=
            rat_lt_of_sq_lt_sq (Rat.mul_pos hu hC) (Rat.mul_pos (Rat.mul_pos (by decide : (0 : Rat) < 2) hv) hD) huC_sq
          have hAeq : u + C = A := by
            dsimp only [u]; rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
          have hBeq : v + D = B := by
            dsimp only [v]; rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
          have hA2 : A * A = u * u + 2 * (u * C) + C * C := by
            rw [← hAeq, Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm C u]
            have h2x : u * C + u * C = 2 * (u * C) := by
              have h2d : (2 : Rat) = 1 + 1 := rat_two_eq_one_add_one
              rw [h2d, Rat.add_mul, Rat.one_mul]
            rw [Rat.add_assoc, ← Rat.add_assoc (u * C) (u * C), h2x, ← Rat.add_assoc]
          have h2B2 : 2 * (B * B) = 2 * (v * v) + 2 * (2 * v * D) + 2 * (D * D) := by
            rw [← hBeq]; exact rat_two_sq_add' v D
          have hsum_lt : u * u + 2 * (u * C) + C * C < 2 * (v * v) + 2 * (2 * v * D) + 2 * (D * D) := by
            have h2uC : 2 * (u * C) < 2 * (2 * v * D) := rat_mul_lt_mul_of_pos_left (by decide) huC
            have h12 : u * u + 2 * (u * C) < 2 * (v * v) + 2 * (2 * v * D) := by
              have s1 : u * u + 2 * (u * C) < 2 * (v * v) + 2 * (u * C) := by
                rw [Rat.add_comm (u * u), Rat.add_comm (2 * (v * v))]
                exact Rat.add_lt_add_left.mpr hgt
              have s2 : 2 * (v * v) + 2 * (u * C) < 2 * (v * v) + 2 * (2 * v * D) :=
                Rat.add_lt_add_left.mpr h2uC
              exact rat_lt_trans s1 s2
            have s3 : u * u + 2 * (u * C) + C * C < 2 * (v * v) + 2 * (2 * v * D) + C * C := by
              rw [Rat.add_comm _ (C * C), Rat.add_comm _ (C * C)]
              exact Rat.add_lt_add_left.mpr h12
            have s4 : 2 * (v * v) + 2 * (2 * v * D) + C * C < 2 * (v * v) + 2 * (2 * v * D) + 2 * (D * D) :=
              Rat.add_lt_add_left.mpr h2
            exact rat_lt_trans s3 s4
          rw [← hA2, ← h2B2] at hsum_lt
          exact False.elim (Rat.lt_irrefl (rat_lt_trans h1 hsum_lt))
  · subst hCA
    have hBD : B < D := by
      have hsq : 2 * (B * B) < 2 * (D * D) := rat_lt_trans h1 h2
      have hsq' : B * B < D * D := by
        have hm := rat_mul_lt_mul_of_pos_left rat_zero_lt_half hsq
        rw [← Rat.mul_assoc (1 / 2) 2 (B * B), ← Rat.mul_assoc (1 / 2) 2 (D * D),
            rat_half_mul_two, Rat.one_mul, Rat.one_mul] at hm
        exact hm
      exact rat_lt_of_sq_lt_sq hB hD hsq'
    left
    have h0 : C - C = 0 := by rw [Rat.sub_eq_add_neg, Rat.add_comm, Rat.neg_add_cancel]
    rw [h0]
    exact ⟨Rat.le_refl, rat_le_of_lt (rat_sub_pos_iff.mpr hBD), Or.inr (rat_sub_pos_iff.mpr hBD)⟩
  · -- A < C: must have B < D and (C - A)^2 < 2 * (D - B)^2
    have hAC : 0 < C - A := rat_sub_pos_iff.mpr hCA
    have hBD : B < D := by
      have hsq : 2 * (B * B) < 2 * (D * D) :=
        rat_lt_trans h1 (rat_lt_trans (rat_sq_lt_sq_of_lt hA hCA) h2)
      have hsq' : B * B < D * D := by
        have hm := rat_mul_lt_mul_of_pos_left rat_zero_lt_half hsq
        rw [← Rat.mul_assoc (1 / 2) 2 (B * B), ← Rat.mul_assoc (1 / 2) 2 (D * D),
            rat_half_mul_two, Rat.one_mul, Rat.one_mul] at hm
        exact hm
      exact rat_lt_of_sq_lt_sq hB hD hsq'
    have hv : 0 < D - B := rat_sub_pos_iff.mpr hBD
    right; right
    refine ⟨?_, hv, ?_⟩
    · have hneg := rat_neg_of_pos hAC
      have heq : -(C - A) = A - C := by
        rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
      rw [heq] at hneg; exact hneg
    · let u := C - A
      let v := D - B
      have hAC2 : (A - C) * (A - C) = u * u := by
        have heq : A - C = -u := (rat_neg_sub C A).symm
        rw [heq, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
      rw [hAC2]
      rcases rat_lt_trichotomy (u * u) (2 * (v * v)) with hlt | heq | hgt
      · exact hlt
      · exact False.elim (rat_sq_ne_two_sq u v (Or.inl (fun h => by dsimp only [u] at h; rw [h] at hAC; exact Rat.lt_irrefl hAC)) heq)
      · -- 2 v^2 < u^2 and 2 B^2 < A^2 => 2(v+B)^2 < (u+A)^2, i.e. 2 D^2 < C^2, contradiction!
        have hvB_sq : (2 * v * B) * (2 * v * B) < (u * A) * (u * A) := by
          have hL : (2 * v * B) * (2 * v * B) = (2 * (v * v)) * (2 * (B * B)) := rat_sq_mul2_eq v B
          have hR : (u * A) * (u * A) = (u * u) * (A * A) := by
            rw [Rat.mul_assoc, ← Rat.mul_assoc A u A, Rat.mul_comm A u, Rat.mul_assoc u, ← Rat.mul_assoc]
          rw [hL, hR]
          have hstep1 := rat_mul_lt_mul_of_pos_right (Rat.mul_pos (by decide : (0 : Rat) < 2) (Rat.mul_pos hB hB)) hgt
          have hstep2 := rat_mul_lt_mul_of_pos_left (Rat.mul_pos hAC hAC) h1
          exact rat_lt_trans hstep1 hstep2
        have hvB : 2 * v * B < u * A :=
          rat_lt_of_sq_lt_sq (Rat.mul_pos (Rat.mul_pos (by decide : (0 : Rat) < 2) hv) hB) (Rat.mul_pos hAC hA) hvB_sq
        have hCeq : u + A = C := by
          dsimp only [u]; rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
        have hDeq : v + B = D := by
          dsimp only [v]; rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
        have hC2 : C * C = u * u + 2 * (u * A) + A * A := by
          rw [← hCeq, Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm A u]
          have h2x : u * A + u * A = 2 * (u * A) := by
            have h2d : (2 : Rat) = 1 + 1 := rat_two_eq_one_add_one
            rw [h2d, Rat.add_mul, Rat.one_mul]
          rw [Rat.add_assoc, ← Rat.add_assoc (u * A) (u * A), h2x, ← Rat.add_assoc]
        have h2D2 : 2 * (D * D) = 2 * (v * v) + 2 * (2 * v * B) + 2 * (B * B) := by
          rw [← hDeq]; exact rat_two_sq_add' v B
        have hsum_lt : 2 * (v * v) + 2 * (2 * v * B) + 2 * (B * B) < u * u + 2 * (u * A) + A * A := by
          have h2vB : 2 * (2 * v * B) < 2 * (u * A) := rat_mul_lt_mul_of_pos_left (by decide) hvB
          have h12 : 2 * (v * v) + 2 * (2 * v * B) < u * u + 2 * (u * A) := by
            have s1 : 2 * (v * v) + 2 * (2 * v * B) < u * u + 2 * (2 * v * B) := by
              rw [Rat.add_comm (2 * (v * v)), Rat.add_comm (u * u)]
              exact Rat.add_lt_add_left.mpr hgt
            have s2 : u * u + 2 * (2 * v * B) < u * u + 2 * (u * A) :=
              Rat.add_lt_add_left.mpr h2vB
            exact rat_lt_trans s1 s2
          have s3 : 2 * (v * v) + 2 * (2 * v * B) + 2 * (B * B) < u * u + 2 * (u * A) + 2 * (B * B) := by
            rw [Rat.add_comm _ (2 * (B * B)), Rat.add_comm _ (2 * (B * B))]
            exact Rat.add_lt_add_left.mpr h12
          have s4 : u * u + 2 * (u * A) + 2 * (B * B) < u * u + 2 * (u * A) + A * A :=
            Rat.add_lt_add_left.mpr h1
          exact rat_lt_trans s3 s4
        rw [← h2D2, ← hC2] at hsum_lt
        exact False.elim (Rat.lt_irrefl (rat_lt_trans h2 hsum_lt))

private lemma posSqrt2_add_nonneg {a b c d : Rat} (h1 : posSqrt2 a b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) : posSqrt2 (a + c) (b + d) := by
  rcases h1 with ⟨ha, hb, hab⟩ | ⟨ha, hb, hsq⟩ | ⟨ha, hb, hsq⟩
  · left
    refine ⟨rat_add_nonneg ha hc, rat_add_nonneg hb hd, ?_⟩
    rcases hab with ha' | hb'
    · left; exact rat_add_pos_nonneg ha' hc
    · right; exact rat_add_pos_nonneg hb' hd
  · have hac : 0 < a + c := rat_add_pos_nonneg ha hc
    rcases rat_lt_trichotomy (b + d) 0 with hbd_neg | hbd_zero | hbd_pos
    · right; left
      refine ⟨hac, hbd_neg, ?_⟩
      have h1 : (b + d) * (b + d) ≤ b * b := by
        -- 0 < -(b + d) ≤ -b
        have hlt : 0 < -(b + d) := rat_neg_pos_of_neg hbd_neg
        have hle : -(b + d) ≤ -b := by
          rcases Rat.le_iff_lt_or_eq.mp hd with hd' | hd0
          · have : b < b + d := by
              have h := Rat.add_lt_add_left (c := b).mpr hd'
              rwa [Rat.add_zero] at h
            have h2 := Rat.add_lt_add_left (c := -(b + d)).mpr this
            rw [Rat.neg_add_cancel] at h2
            have h3 := Rat.add_lt_add_left (c := -b).mpr h2
            rw [Rat.add_zero, ← Rat.add_assoc, Rat.add_comm (-b) (-(b + d)),
                Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h3
            exact rat_le_of_lt h3
          · rw [← hd0, Rat.add_zero]; exact Rat.le_refl
        have hsq1 : (-(b + d)) * (-(b + d)) ≤ (-b) * (-b) :=
          Rat.le_trans (rat_mul_le_mul_of_nonneg_left (rat_le_of_lt hlt) hle)
            (by rw [Rat.mul_comm (-(b+d)) (-b), Rat.mul_comm (-b) (-b)]
                exact rat_mul_le_mul_of_nonneg_left (Rat.le_trans (rat_le_of_lt hlt) hle) hle)
        simpa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] using hsq1
      have h2 : a * a ≤ (a + c) * (a + c) := by
        have hle : a ≤ a + c := by
          rcases Rat.le_iff_lt_or_eq.mp hc with hc' | hc0
          · have h := Rat.add_lt_add_left (c := a).mpr hc'
            rw [Rat.add_zero] at h; exact rat_le_of_lt h
          · rw [← hc0, Rat.add_zero]; exact Rat.le_refl
        exact Rat.le_trans (rat_mul_le_mul_of_nonneg_left (rat_le_of_lt ha) hle)
          (by rw [Rat.mul_comm a (a + c), Rat.mul_comm (a + c) (a + c)]
              exact rat_mul_le_mul_of_nonneg_left (rat_le_of_lt hac) hle)
      have h3 : 2 * ((b + d) * (b + d)) ≤ 2 * (b * b) :=
        rat_mul_le_mul_of_nonneg_left (by decide : (0 : Rat) ≤ 2) h1
      exact rat_lt_of_le_of_lt h3 (rat_lt_of_lt_of_le hsq h2)
    · left; rw [hbd_zero]; exact ⟨rat_le_of_lt hac, Rat.le_refl, Or.inl hac⟩
    · left; exact ⟨rat_le_of_lt hac, rat_le_of_lt hbd_pos, Or.inl hac⟩
  · have hbd : 0 < b + d := rat_add_pos_nonneg hb hd
    rcases rat_lt_trichotomy (a + c) 0 with hac_neg | hac_zero | hac_pos
    · right; right
      refine ⟨hac_neg, hbd, ?_⟩
      have h1 : (a + c) * (a + c) ≤ a * a := by
        have hlt : 0 < -(a + c) := rat_neg_pos_of_neg hac_neg
        have hle : -(a + c) ≤ -a := by
          rcases Rat.le_iff_lt_or_eq.mp hc with hc' | hc0
          · have : a < a + c := by
              have h := Rat.add_lt_add_left (c := a).mpr hc'
              rwa [Rat.add_zero] at h
            have h2 := Rat.add_lt_add_left (c := -(a + c)).mpr this
            rw [Rat.neg_add_cancel] at h2
            have h3 := Rat.add_lt_add_left (c := -a).mpr h2
            rw [Rat.add_zero, ← Rat.add_assoc, Rat.add_comm (-a) (-(a + c)),
                Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h3
            exact rat_le_of_lt h3
          · rw [← hc0, Rat.add_zero]; exact Rat.le_refl
        have hsq1 : (-(a + c)) * (-(a + c)) ≤ (-a) * (-a) :=
          Rat.le_trans (rat_mul_le_mul_of_nonneg_left (rat_le_of_lt hlt) hle)
            (by rw [Rat.mul_comm (-(a+c)) (-a), Rat.mul_comm (-a) (-a)]
                exact rat_mul_le_mul_of_nonneg_left (Rat.le_trans (rat_le_of_lt hlt) hle) hle)
        simpa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] using hsq1
      have h2 : b * b ≤ (b + d) * (b + d) := by
        have hle : b ≤ b + d := by
          rcases Rat.le_iff_lt_or_eq.mp hd with hd' | hd0
          · have h := Rat.add_lt_add_left (c := b).mpr hd'
            rw [Rat.add_zero] at h; exact rat_le_of_lt h
          · rw [← hd0, Rat.add_zero]; exact Rat.le_refl
        exact Rat.le_trans (rat_mul_le_mul_of_nonneg_left (rat_le_of_lt hb) hle)
          (by rw [Rat.mul_comm b (b + d), Rat.mul_comm (b + d) (b + d)]
              exact rat_mul_le_mul_of_nonneg_left (rat_le_of_lt hbd) hle)
      have h3 : 2 * (b * b) ≤ 2 * ((b + d) * (b + d)) :=
        rat_mul_le_mul_of_nonneg_left (by decide : (0 : Rat) ≤ 2) h2
      exact rat_lt_of_le_of_lt h1 (rat_lt_of_lt_of_le hsq h3)
    · left; rw [hac_zero]; exact ⟨Rat.le_refl, rat_le_of_lt hbd, Or.inr hbd⟩
    · left; exact ⟨rat_le_of_lt hac_pos, rat_le_of_lt hbd, Or.inl hac_pos⟩

private lemma posSqrt2_add {a b c d : Rat} (h1 : posSqrt2 a b) (h2 : posSqrt2 c d) :
    posSqrt2 (a + c) (b + d) := by
  rcases h1 with ⟨ha, hb, hab⟩ | ⟨ha, hb, hsq1⟩ | ⟨ha, hb, hsq1⟩
  · rw [Rat.add_comm a c, Rat.add_comm b d]
    exact posSqrt2_add_nonneg h2 ha hb
  · rcases h2 with ⟨hc, hd, _⟩ | ⟨hc, hd, hsq2⟩ | ⟨hc, hd, hsq2⟩
    · exact posSqrt2_add_nonneg (Or.inr (Or.inl ⟨ha, hb, hsq1⟩)) hc hd
    · -- B + B: a, c > 0, b, d < 0, 2 b^2 < a^2, 2 d^2 < c^2
      right; left
      refine ⟨rat_add_pos ha hc, ?_, ?_⟩
      · have h := rat_add_pos (rat_neg_pos_of_neg hb) (rat_neg_pos_of_neg hd)
        have h' := rat_neg_of_pos h
        rwa [Rat.neg_add, Rat.neg_neg, Rat.neg_neg] at h'
      · have hbd_sq : (2 * (-b) * (-d)) * (2 * (-b) * (-d)) < (a * c) * (a * c) := by
          have hL : (2 * (-b) * (-d)) * (2 * (-b) * (-d)) = (2 * (b * b)) * (2 * (d * d)) := by
            rw [rat_sq_mul2_eq (-b) (-d), Rat.neg_mul b (-b), Rat.mul_neg b b, Rat.neg_neg,
                Rat.neg_mul d (-d), Rat.mul_neg d d, Rat.neg_neg]
          have hR : (a * c) * (a * c) = (a * a) * (c * c) := by
            rw [Rat.mul_assoc, ← Rat.mul_assoc c a c, Rat.mul_comm c a, Rat.mul_assoc a, ← Rat.mul_assoc]
          rw [hL, hR]
          have s1 := rat_mul_lt_mul_of_pos_right (Rat.mul_pos (by decide : (0 : Rat) < 2) (rat_mul_pos_of_neg hd hd)) hsq1
          have s2 := rat_mul_lt_mul_of_pos_left (Rat.mul_pos ha ha) hsq2
          exact rat_lt_trans s1 s2
        have hbd : 2 * (b * d) < a * c := by
          have h := rat_lt_of_sq_lt_sq
            (Rat.mul_pos (Rat.mul_pos (by decide : (0 : Rat) < 2) (rat_neg_pos_of_neg hb)) (rat_neg_pos_of_neg hd))
            (Rat.mul_pos ha hc) hbd_sq
          rw [Rat.mul_assoc 2 (-b) (-d), Rat.neg_mul b (-d), Rat.mul_neg b d, Rat.neg_neg] at h; exact h
        have hL : 2 * ((b + d) * (b + d)) = 2 * (b * b) + 2 * (2 * (b * d)) + 2 * (d * d) := rat_two_sq_add b d
        have hR : (a + c) * (a + c) = a * a + 2 * (a * c) + c * c := by
          rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm c a]
          have h2x : a * c + a * c = 2 * (a * c) := by
            have h2d : (2 : Rat) = 1 + 1 := rat_two_eq_one_add_one
            rw [h2d, Rat.add_mul, Rat.one_mul]
          rw [Rat.add_assoc, ← Rat.add_assoc (a * c) (a * c), h2x, ← Rat.add_assoc]
        rw [hL, hR]
        have h2bd : 2 * (2 * (b * d)) < 2 * (a * c) := rat_mul_lt_mul_of_pos_left (by decide) hbd
        have h12 : 2 * (b * b) + 2 * (2 * (b * d)) < a * a + 2 * (a * c) :=
          rat_lt_trans (by rw [Rat.add_comm (2 * (b * b)), Rat.add_comm (a * a)]; exact Rat.add_lt_add_left.mpr hsq1)
                       (Rat.add_lt_add_left.mpr h2bd)
        exact rat_lt_trans (by rw [Rat.add_comm _ (2 * (d * d)), Rat.add_comm _ (2 * (d * d))]; exact Rat.add_lt_add_left.mpr h12)
                           (Rat.add_lt_add_left.mpr hsq2)
    · -- B + C
      have h := posSqrt2_add_pos_case ha (rat_neg_pos_of_neg hb) (rat_neg_pos_of_neg hc) hd
        (by simpa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] using hsq1)
        (by simpa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] using hsq2)
      have heq1 : a - -c = a + c := by rw [Rat.sub_eq_add_neg, Rat.neg_neg]
      have heq2 : d - -b = b + d := by rw [Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_comm]
      rwa [heq1, heq2] at h
  · rcases h2 with ⟨hc, hd, _⟩ | ⟨hc, hd, hsq2⟩ | ⟨hc, hd, hsq2⟩
    · exact posSqrt2_add_nonneg (Or.inr (Or.inr ⟨ha, hb, hsq1⟩)) hc hd
    · -- C + B
      have h := posSqrt2_add_pos_case hc (rat_neg_pos_of_neg hd) (rat_neg_pos_of_neg ha) hb
        (by simpa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] using hsq2)
        (by simpa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] using hsq1)
      have heq1 : c - -a = a + c := by rw [Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_comm]
      have heq2 : b - -d = b + d := by rw [Rat.sub_eq_add_neg, Rat.neg_neg]
      rwa [heq1, heq2] at h
    · -- C + C: a, c < 0, b, d > 0, a^2 < 2 b^2, c^2 < 2 d^2
      right; right
      refine ⟨?_, rat_add_pos hb hd, ?_⟩
      · have h := rat_add_pos (rat_neg_pos_of_neg ha) (rat_neg_pos_of_neg hc)
        have h' := rat_neg_of_pos h
        rwa [Rat.neg_add, Rat.neg_neg, Rat.neg_neg] at h'
      · have hac_sq : ((-a) * (-c)) * ((-a) * (-c)) < (2 * b * d) * (2 * b * d) := by
          have hL : ((-a) * (-c)) * ((-a) * (-c)) = (a * a) * (c * c) := by
            have hna : (-a) * (-a) = a * a := by rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
            have hnc : (-c) * (-c) = c * c := by rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
            rw [Rat.mul_assoc, ← Rat.mul_assoc (-c) (-a) (-c), Rat.mul_comm (-c) (-a),
                Rat.mul_assoc (-a), ← Rat.mul_assoc, hna, hnc]
          have hR : (2 * b * d) * (2 * b * d) = (2 * (b * b)) * (2 * (d * d)) := rat_sq_mul2_eq b d
          rw [hL, hR]
          have s1 := rat_mul_lt_mul_of_pos_right (rat_mul_pos_of_neg hc hc) hsq1
          have s2 := rat_mul_lt_mul_of_pos_left (Rat.mul_pos (by decide : (0 : Rat) < 2) (Rat.mul_pos hb hb)) hsq2
          exact rat_lt_trans s1 s2
        have hac : a * c < 2 * (b * d) := by
          have h := rat_lt_of_sq_lt_sq
            (Rat.mul_pos (rat_neg_pos_of_neg ha) (rat_neg_pos_of_neg hc))
            (Rat.mul_pos (Rat.mul_pos (by decide : (0 : Rat) < 2) hb) hd) hac_sq
          rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.mul_assoc] at h
        have hL : (a + c) * (a + c) = a * a + 2 * (a * c) + c * c := by
          rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm c a]
          have h2x : a * c + a * c = 2 * (a * c) := by
            have h2d : (2 : Rat) = 1 + 1 := rat_two_eq_one_add_one
            rw [h2d, Rat.add_mul, Rat.one_mul]
          rw [Rat.add_assoc, ← Rat.add_assoc (a * c) (a * c), h2x, ← Rat.add_assoc]
        have hR : 2 * ((b + d) * (b + d)) = 2 * (b * b) + 2 * (2 * (b * d)) + 2 * (d * d) := rat_two_sq_add b d
        rw [hL, hR]
        have h2ac : 2 * (a * c) < 2 * (2 * (b * d)) := rat_mul_lt_mul_of_pos_left (by decide) hac
        have h12 : a * a + 2 * (a * c) < 2 * (b * b) + 2 * (2 * (b * d)) :=
          rat_lt_trans (by rw [Rat.add_comm (a * a), Rat.add_comm (2 * (b * b))]; exact Rat.add_lt_add_left.mpr hsq1)
                       (Rat.add_lt_add_left.mpr h2ac)
        exact rat_lt_trans (by rw [Rat.add_comm _ (c * c), Rat.add_comm _ (c * c)]; exact Rat.add_lt_add_left.mpr h12)
                           (Rat.add_lt_add_left.mpr hsq2)

private lemma posSqrt2_mul_pos_rat {a b c : Rat} (h : posSqrt2 a b) (hc : 0 < c) :
    posSqrt2 (c * a) (c * b) := by
  rcases h with ⟨ha, hb, hab⟩ | ⟨ha, hb, hsq⟩ | ⟨ha, hb, hsq⟩
  · left
    refine ⟨rat_mul_nonneg (rat_le_of_lt hc) ha,
            rat_mul_nonneg (rat_le_of_lt hc) hb, ?_⟩
    rcases hab with ha' | hb'
    · left; exact Rat.mul_pos hc ha'
    · right; exact Rat.mul_pos hc hb'
  · right; left
    refine ⟨Rat.mul_pos hc ha, ?_, ?_⟩
    · have h := Rat.mul_pos hc (rat_neg_pos_of_neg hb)
      rw [Rat.mul_neg] at h
      have h' := rat_neg_of_pos h; rwa [Rat.neg_neg] at h'
    · have hm := rat_mul_lt_mul_of_pos_left (Rat.mul_pos hc hc) hsq
      have hL : c * c * (2 * (b * b)) = 2 * (c * b * (c * b)) := rat_mul2_sq_eq c b
      have hR : c * c * (a * a) = c * a * (c * a) := rat_mul_sq_eq c a
      rwa [hL, hR] at hm
  · right; right
    refine ⟨?_, Rat.mul_pos hc hb, ?_⟩
    · have h := Rat.mul_pos hc (rat_neg_pos_of_neg ha)
      rw [Rat.mul_neg] at h
      have h' := rat_neg_of_pos h; rwa [Rat.neg_neg] at h'
    · have hm := rat_mul_lt_mul_of_pos_left (Rat.mul_pos hc hc) hsq
      have hL : c * c * (a * a) = c * a * (c * a) := rat_mul_sq_eq c a
      have hR : c * c * (2 * (b * b)) = 2 * (c * b * (c * b)) := rat_mul2_sq_eq c b
      rwa [hL, hR] at hm

private lemma posSqrt2_mul_sqrt2 {a b : Rat} (h : posSqrt2 a b) : posSqrt2 (2 * b) a := by
  rcases h with ⟨ha, hb, hab⟩ | ⟨ha, hb, hsq⟩ | ⟨ha, hb, hsq⟩
  · left
    refine ⟨rat_mul_nonneg (by decide : (0 : Rat) ≤ 2) hb, ha, ?_⟩
    rcases hab with ha' | hb'
    · right; exact ha'
    · left; exact Rat.mul_pos (by decide) hb'
  · right; right
    refine ⟨?_, ha, ?_⟩
    · have h := Rat.mul_pos (by decide : (0 : Rat) < 2) (rat_neg_pos_of_neg hb)
      rw [Rat.mul_neg] at h
      have h' := rat_neg_of_pos h; rwa [Rat.neg_neg] at h'
    · have hm := rat_mul_lt_mul_of_pos_left (by decide : (0 : Rat) < 2) hsq
      have hL : 2 * (2 * (b * b)) = (2 * b) * (2 * b) := by
        rw [← Rat.mul_assoc 2 2 (b * b)]; exact rat_mul_sq_eq 2 b
      rwa [hL] at hm
  · right; left
    refine ⟨Rat.mul_pos (by decide) hb, ha, ?_⟩
    have hm := rat_mul_lt_mul_of_pos_left (by decide : (0 : Rat) < 2) hsq
    have hR : 2 * (2 * (b * b)) = (2 * b) * (2 * b) := by
      rw [← Rat.mul_assoc 2 2 (b * b)]; exact rat_mul_sq_eq 2 b
    rwa [hR] at hm

private lemma posSqrt2_mul {a b c d : Rat} (h1 : posSqrt2 a b) (h2 : posSqrt2 c d) :
    posSqrt2 (a * c + 2 * b * d) (a * d + b * c) := by
  -- Decompose (c + d*sqrt2) by cases on c, d using posSqrt2_add, posSqrt2_mul_pos_rat, posSqrt2_mul_sqrt2!
  rcases h2 with ⟨hc, hd, hcd⟩ | ⟨hc, hd, hsq2⟩ | ⟨hc, hd, hsq2⟩
  · rcases Rat.le_iff_lt_or_eq.mp hc with hc' | hc0
    · rcases Rat.le_iff_lt_or_eq.mp hd with hd' | hd0
      · have p1 := posSqrt2_mul_pos_rat h1 hc'
        have p2 := posSqrt2_mul_pos_rat (posSqrt2_mul_sqrt2 h1) hd'
        have p3 := posSqrt2_add p1 p2
        have e1 : c * a + d * (2 * b) = a * c + 2 * b * d := by
          rw [Rat.mul_comm c a, Rat.mul_comm d (2 * b)]
        have e2 : c * b + d * a = a * d + b * c := by
          rw [Rat.add_comm, Rat.mul_comm d a, Rat.mul_comm c b]
        rwa [e1, e2] at p3
      · rw [← hd0, Rat.mul_zero, Rat.mul_zero, Rat.add_zero, Rat.zero_add]
        have p1 := posSqrt2_mul_pos_rat h1 hc'
        rwa [Rat.mul_comm c a, Rat.mul_comm c b] at p1
    · rw [← hc0] at hcd ⊢
      have hd' : 0 < d := by rcases hcd with h | h; exact False.elim (Rat.lt_irrefl h); exact h
      rw [Rat.mul_zero, Rat.mul_zero, Rat.zero_add, Rat.add_zero]
      have p2 := posSqrt2_mul_pos_rat (posSqrt2_mul_sqrt2 h1) hd'
      rwa [Rat.mul_comm d (2 * b), Rat.mul_comm d a] at p2
  · -- c > 0, d < 0, 2 d^2 < c^2: multiply by (c - d*sqrt2) > 0? No!
    -- Even simpler: (a + b√2)(c + d√2) = c(a + b√2) - (-d)(2b + a√2).
    -- Wait: (c + d√2) = (c^2 - 2 d^2) / (c - d√2), where c^2 - 2 d^2 > 0 and c > 0, -d > 0!
    -- So (a + b√2)(c + d√2) * (c - d√2) = (c^2 - 2 d^2) * (a + b√2) > 0!
    -- Since (c - d√2) > 0, by trichotomy of product (x, y), if (x, y) ≤ 0 then (x, y)*(c - d√2) ≤ 0, contradiction!
    have hnorm : 0 < c * c - 2 * (d * d) := rat_sub_pos_iff.mpr hsq2
    have hconj : posSqrt2 c (-d) := Or.inl ⟨rat_le_of_lt hc, rat_le_of_lt (rat_neg_pos_of_neg hd), Or.inl hc⟩
    -- We already proved posSqrt2 * (nonneg, nonneg) is posSqrt2!
    have hmul_nn : ∀ u v : Rat, posSqrt2 u v →
        posSqrt2 (u * c + 2 * v * (-d)) (u * (-d) + v * c) := by
      intro u v huv
      have p1 := posSqrt2_mul_pos_rat huv hc
      have p2 := posSqrt2_mul_pos_rat (posSqrt2_mul_sqrt2 huv) (rat_neg_pos_of_neg hd)
      have p3 := posSqrt2_add p1 p2
      have e1 : c * u + (-d) * (2 * v) = u * c + 2 * v * (-d) := by
        rw [Rat.mul_comm c u, Rat.mul_comm (-d) (2 * v)]
      have e2 : c * v + (-d) * u = u * (-d) + v * c := by
        rw [Rat.add_comm, Rat.mul_comm (-d) u, Rat.mul_comm c v]
      rwa [e1, e2] at p3
    let x := a * c + 2 * b * d
    let y := a * d + b * c
    have hid1 : x * c + 2 * y * (-d) = (c * c - 2 * (d * d)) * a := by
      dsimp only [x, y]
      rw [Rat.add_mul, Rat.mul_add, Rat.add_mul, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul]
      simp only [Rat.mul_neg, Rat.mul_assoc]
      have h1' : a * (c * c) = c * (c * a) := by rw [Rat.mul_comm a (c * c), Rat.mul_assoc]
      have h2' : 2 * (b * (d * c)) + -(2 * (b * (c * d))) = 0 := by
        rw [Rat.mul_comm d c, Rat.add_comm, Rat.neg_add_cancel]
      have h3' : -(2 * (a * (d * d))) = -(2 * (d * (d * a))) := by
        rw [Rat.mul_comm a (d * d), Rat.mul_assoc]
      rw [h1', Rat.add_assoc, ← Rat.add_assoc (2 * (b * (d * c))),
          Rat.add_comm (2 * (b * (d * c))) (-(2 * (a * (d * d)))),
          Rat.add_assoc (-(2 * (a * (d * d)))), h2', Rat.add_zero, h3']
    have hid2 : x * (-d) + y * c = (c * c - 2 * (d * d)) * b := by
      dsimp only [x, y]
      rw [Rat.add_mul, Rat.add_mul, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul]
      simp only [Rat.mul_neg, Rat.mul_assoc]
      have h1' : -(a * (c * d)) + a * (d * c) = 0 := by
        rw [Rat.mul_comm c d, Rat.neg_add_cancel]
      have h2' : -(2 * (b * (d * d))) = -(2 * (d * (d * b))) := by
        rw [Rat.mul_comm b (d * d), Rat.mul_assoc]
      have h3' : b * (c * c) = c * (c * b) := by rw [Rat.mul_comm b (c * c), Rat.mul_assoc]
      rw [Rat.add_assoc, ← Rat.add_assoc (-(2 * (b * (d * d)))),
          Rat.add_comm (-(2 * (b * (d * d)))) (a * (d * c)),
          ← Rat.add_assoc (-(a * (c * d))), ← Rat.add_assoc (-(a * (c * d))), h1', Rat.zero_add,
          Rat.add_comm (-(2 * (b * (d * d)))) (b * (c * c)), h2', h3']
    have hprod_pos : posSqrt2 (x * c + 2 * y * (-d)) (x * (-d) + y * c) := by
      rw [hid1, hid2]; exact posSqrt2_mul_pos_rat h1 hnorm
    rcases posSqrt2_trich x y with hpos | ⟨hx0, hy0⟩ | hneg
    · exact hpos
    · rw [hx0, hy0, Rat.zero_mul, Rat.mul_zero, Rat.zero_mul, Rat.add_zero] at hprod_pos
      exact False.elim (posSqrt2_not_zero hprod_pos)
    · have hneg_prod := hmul_nn (-x) (-y) hneg
      have hsum := posSqrt2_add hprod_pos hneg_prod
      have hz1 : (x * c + 2 * y * (-d)) + ((-x) * c + 2 * (-y) * (-d)) = 0 := by
        simp only [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
        rw [Rat.add_assoc, ← Rat.add_assoc (-(2 * y * d)),
            Rat.add_comm (-(2 * y * d)) (-(x * c)), ← Rat.add_assoc, ← Rat.add_assoc,
            Rat.add_comm (x * c) (-(x * c)), Rat.neg_add_cancel, Rat.zero_add, Rat.neg_add_cancel]
      have hz2 : (x * (-d) + y * c) + ((-x) * (-d) + (-y) * c) = 0 := by
        simp only [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
        rw [Rat.add_assoc, ← Rat.add_assoc (y * c),
            Rat.add_comm (y * c) (x * d), ← Rat.add_assoc, ← Rat.add_assoc,
            Rat.neg_add_cancel, Rat.zero_add, Rat.add_comm, Rat.neg_add_cancel]
      rw [hz1, hz2] at hsum
      exact False.elim (posSqrt2_not_zero hsum)
  · -- c < 0, d > 0, c^2 < 2 d^2: multiply by (-c + d*sqrt2) > 0, giving (2 d^2 - c^2) * (a + b*sqrt2) > 0!
    have hnorm : 0 < 2 * (d * d) - c * c := rat_sub_pos_iff.mpr hsq2
    have hmul_nn : ∀ u v : Rat, posSqrt2 u v →
        posSqrt2 (u * (-c) + 2 * v * d) (u * d + v * (-c)) := by
      intro u v huv
      have p1 := posSqrt2_mul_pos_rat huv (rat_neg_pos_of_neg hc)
      have p2 := posSqrt2_mul_pos_rat (posSqrt2_mul_sqrt2 huv) hd
      have p3 := posSqrt2_add p1 p2
      have e1 : (-c) * u + d * (2 * v) = u * (-c) + 2 * v * d := by
        rw [Rat.mul_comm (-c) u, Rat.mul_comm d (2 * v)]
      have e2 : (-c) * v + d * u = u * d + v * (-c) := by
        rw [Rat.add_comm, Rat.mul_comm d u, Rat.mul_comm (-c) v]
      rwa [e1, e2] at p3
    let x := a * c + 2 * b * d
    let y := a * d + b * c
    have hid1 : x * (-c) + 2 * y * d = (2 * (d * d) - c * c) * a := by
      dsimp only [x, y]
      rw [Rat.add_mul, Rat.mul_add, Rat.add_mul, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul]
      simp only [Rat.mul_neg, Rat.mul_assoc]
      have h1' : -(a * (c * c)) = -(c * (c * a)) := by rw [Rat.mul_comm a (c * c), Rat.mul_assoc]
      have h2' : -(2 * (b * (d * c))) + 2 * (b * (c * d)) = 0 := by
        rw [Rat.mul_comm d c, Rat.neg_add_cancel]
      have h3' : 2 * (a * (d * d)) = 2 * (d * (d * a)) := by
        rw [Rat.mul_comm a (d * d), Rat.mul_assoc]
      rw [h1', Rat.add_assoc, ← Rat.add_assoc (-(2 * (b * (d * c)))),
          Rat.add_comm (-(2 * (b * (d * c)))) (2 * (a * (d * d))),
          Rat.add_assoc (2 * (a * (d * d))), h2', Rat.add_zero,
          Rat.add_comm (-(c * (c * a))) (2 * (a * (d * d))), h3']
    have hid2 : x * d + y * (-c) = (2 * (d * d) - c * c) * b := by
      dsimp only [x, y]
      rw [Rat.add_mul, Rat.add_mul, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul]
      simp only [Rat.mul_neg, Rat.mul_assoc]
      have h1' : a * (c * d) + -(a * (d * c)) = 0 := by
        rw [Rat.mul_comm c d, Rat.add_comm, Rat.neg_add_cancel]
      have h2' : 2 * (b * (d * d)) = 2 * (d * (d * b)) := by
        rw [Rat.mul_comm b (d * d), Rat.mul_assoc]
      have h3' : -(b * (c * c)) = -(c * (c * b)) := by rw [Rat.mul_comm b (c * c), Rat.mul_assoc]
      rw [Rat.add_assoc, ← Rat.add_assoc (2 * (b * (d * d))),
          Rat.add_comm (2 * (b * (d * d))) (-(a * (d * c))),
          ← Rat.add_assoc (a * (c * d)), ← Rat.add_assoc (a * (c * d)), h1', Rat.zero_add, h2', h3']
    have hprod_pos : posSqrt2 (x * (-c) + 2 * y * d) (x * d + y * (-c)) := by
      rw [hid1, hid2]; exact posSqrt2_mul_pos_rat h1 hnorm
    rcases posSqrt2_trich x y with hpos | ⟨hx0, hy0⟩ | hneg
    · exact hpos
    · rw [hx0, hy0, Rat.zero_mul, Rat.mul_zero, Rat.zero_mul, Rat.add_zero] at hprod_pos
      exact False.elim (posSqrt2_not_zero hprod_pos)
    · have hneg_prod := hmul_nn (-x) (-y) hneg
      have hsum := posSqrt2_add hprod_pos hneg_prod
      have hz1 : (x * (-c) + 2 * y * d) + ((-x) * (-c) + 2 * (-y) * d) = 0 := by
        simp only [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
        rw [Rat.add_assoc, ← Rat.add_assoc (2 * y * d),
            Rat.add_comm (2 * y * d) (x * c), ← Rat.add_assoc, ← Rat.add_assoc,
            Rat.neg_add_cancel, Rat.zero_add, Rat.add_comm, Rat.neg_add_cancel]
      have hz2 : (x * d + y * (-c)) + ((-x) * d + (-y) * (-c)) = 0 := by
        simp only [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
        rw [Rat.add_assoc, ← Rat.add_assoc (-(y * c)),
            Rat.add_comm (-(y * c)) (-(x * d)), ← Rat.add_assoc, ← Rat.add_assoc,
            Rat.add_comm (x * d) (-(x * d)), Rat.neg_add_cancel, Rat.zero_add, Rat.neg_add_cancel]
      rw [hz1, hz2] at hsum
      exact False.elim (posSqrt2_not_zero hsum)

private def qSqrt2Field : OrderedFieldS where
  E := Rat × Rat
  zero := (0, 0)
  one := (1, 0)
  add x y := (x.1 + y.1, x.2 + y.2)
  neg x := (-x.1, -x.2)
  mul x y := (x.1 * y.1 + 2 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
  inv x :=
    let D := x.1 * x.1 - 2 * (x.2 * x.2)
    (x.1 * D⁻¹, (-x.2) * D⁻¹)
  lt x y := posSqrt2 (y.1 - x.1) (y.2 - x.2)
  add_assoc := fun a b c => Prod.ext (Rat.add_assoc _ _ _) (Rat.add_assoc _ _ _)
  add_comm := fun a b => Prod.ext (Rat.add_comm _ _) (Rat.add_comm _ _)
  zero_add := fun a => Prod.ext (Rat.zero_add _) (Rat.zero_add _)
  add_left_neg := fun a => Prod.ext (Rat.neg_add_cancel _) (Rat.neg_add_cancel _)
  mul_assoc := fun a b c => by
    apply Prod.ext
    · simp only [Rat.add_mul, Rat.mul_add, Rat.mul_assoc]
      have h1 : 2 * (a.2 * (b.2 * c.1)) + 2 * (a.1 * (b.2 * c.2)) =
          2 * (a.1 * (b.2 * c.2)) + 2 * (a.2 * (b.2 * c.1)) := Rat.add_comm _ _
      have h2 : a.1 * (2 * (b.2 * c.2)) = 2 * (a.1 * (b.2 * c.2)) := by
        rw [← Rat.mul_assoc, Rat.mul_comm a.1 2, Rat.mul_assoc]
      have h3 : 2 * (a.2 * (b.1 * c.2)) + 2 * (a.2 * (b.2 * c.1)) =
          2 * (a.2 * (b.2 * c.1)) + 2 * (a.2 * (b.1 * c.2)) := Rat.add_comm _ _
      rw [h2, Rat.add_assoc, Rat.add_assoc]
      congr 1
      rw [← Rat.add_assoc (2 * (a.2 * (b.2 * c.1))), h1, Rat.add_assoc, h3]
    · simp only [Rat.add_mul, Rat.mul_add, Rat.mul_assoc]
      have h1 : 2 * (a.2 * (b.2 * c.2)) = a.2 * (2 * (b.2 * c.2)) := by
        rw [← Rat.mul_assoc, Rat.mul_comm 2 a.2, Rat.mul_assoc]
      rw [Rat.add_assoc, Rat.add_assoc, ← Rat.add_assoc (2 * (a.2 * (b.2 * c.2))),
          Rat.add_comm (2 * (a.2 * (b.2 * c.2))), Rat.add_assoc, h1,
          Rat.add_comm (a.2 * (2 * (b.2 * c.2))) (a.2 * (b.1 * c.1))]
  mul_comm := fun a b => by
    apply Prod.ext
    · dsimp only; rw [Rat.mul_comm a.1 b.1, Rat.mul_assoc 2, Rat.mul_comm a.2 b.2, ← Rat.mul_assoc]
    · dsimp only; rw [Rat.add_comm, Rat.mul_comm a.1 b.2, Rat.mul_comm a.2 b.1]
  one_mul := fun a => by
    apply Prod.ext <;> simp [Rat.one_mul, Rat.zero_mul, Rat.mul_zero, Rat.add_zero]
  left_distrib := fun a b c => by
    apply Prod.ext
    · simp only [Rat.mul_add]
      rw [Rat.add_assoc, ← Rat.add_assoc (a.1 * c.1), Rat.add_comm (a.1 * c.1) (2 * a.2 * b.2),
          Rat.add_assoc (2 * a.2 * b.2), ← Rat.add_assoc]
    · simp only [Rat.mul_add]
      rw [Rat.add_assoc, ← Rat.add_assoc (a.1 * c.2), Rat.add_comm (a.1 * c.2) (a.2 * b.1),
          Rat.add_assoc (a.2 * b.1), ← Rat.add_assoc]
  one_ne_zero := by intro h; have := congrArg Prod.fst h; exact (by decide : (1 : Rat) ≠ 0) this
  mul_inv_cancel := fun a ha => by
    have hne : a.1 ≠ 0 ∨ a.2 ≠ 0 := by
      apply Classical.byContradiction; intro h
      apply ha; apply Prod.ext
      · apply Classical.byContradiction; intro h1; exact h (Or.inl h1)
      · apply Classical.byContradiction; intro h2; exact h (Or.inr h2)
    have hD : a.1 * a.1 - 2 * (a.2 * a.2) ≠ 0 := by
      intro h0
      have h1 : a.1 * a.1 = 2 * (a.2 * a.2) := by
        have := congrArg (· + 2 * (a.2 * a.2)) h0
        rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add] at this
        exact this
      exact rat_sq_ne_two_sq a.1 a.2 hne h1
    apply Prod.ext
    · dsimp only
      have h1 : a.1 * (a.1 * (a.1 * a.1 - 2 * (a.2 * a.2))⁻¹) +
          2 * a.2 * (-a.2 * (a.1 * a.1 - 2 * (a.2 * a.2))⁻¹) =
          (a.1 * a.1 - 2 * (a.2 * a.2)) * (a.1 * a.1 - 2 * (a.2 * a.2))⁻¹ := by
        rw [← Rat.mul_assoc a.1 a.1, ← Rat.mul_assoc (2 * a.2) (-a.2), ← Rat.add_mul]
        congr 1
        rw [Rat.sub_eq_add_neg, Rat.mul_neg, Rat.mul_assoc]
      rw [h1, Rat.mul_inv_cancel _ hD]
    · dsimp only
      rw [← Rat.mul_assoc a.1 (-a.2), ← Rat.mul_assoc a.2 a.1, ← Rat.add_mul, Rat.mul_neg,
          Rat.mul_comm a.2 a.1, Rat.neg_add_cancel, Rat.zero_mul]
  lt_irrefl := fun a h => by
    have h1 : a.1 - a.1 = 0 := by rw [Rat.sub_eq_add_neg, Rat.add_comm, Rat.neg_add_cancel]
    have h2 : a.2 - a.2 = 0 := by rw [Rat.sub_eq_add_neg, Rat.add_comm, Rat.neg_add_cancel]
    rw [h1, h2] at h; exact posSqrt2_not_zero h
  lt_trans := fun a b c hab hbc => by
    have h := posSqrt2_add hab hbc
    have e1 : (b.1 - a.1) + (c.1 - b.1) = c.1 - a.1 := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.add_comm (b.1 + -a.1), Rat.add_assoc, ← Rat.add_assoc (-b.1) b.1,
          Rat.neg_add_cancel, Rat.zero_add]
    have e2 : (b.2 - a.2) + (c.2 - b.2) = c.2 - a.2 := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.add_comm (b.2 + -a.2), Rat.add_assoc, ← Rat.add_assoc (-b.2) b.2,
          Rat.neg_add_cancel, Rat.zero_add]
    rwa [e1, e2] at h
  lt_trichotomy := fun a b => by
    rcases posSqrt2_trich (b.1 - a.1) (b.2 - a.2) with h1 | ⟨h1, h2⟩ | h3
    · exact Or.inl h1
    · right; left
      apply Prod.ext
      · have := congrArg (· + a.1) h1
        rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add] at this
        exact this.symm
      · have := congrArg (· + a.2) h2
        rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add] at this
        exact this.symm
    · right; right
      have e1 : -(b.1 - a.1) = a.1 - b.1 := by
        rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
      have e2 : -(b.2 - a.2) = a.2 - b.2 := by
        rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
      rwa [e1, e2] at h3
  add_lt_add_left := fun a b c hab => by
    have e1 : (c.1 + b.1) - (c.1 + a.1) = b.1 - a.1 := by
      rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc, ← Rat.add_assoc b.1 (-c.1),
          Rat.add_comm b.1 (-c.1), Rat.add_assoc (-c.1) b.1 (-a.1),
          ← Rat.add_assoc c.1 (-c.1), Rat.add_comm c.1 (-c.1),
          Rat.neg_add_cancel, Rat.zero_add, ← Rat.sub_eq_add_neg]
    have e2 : (c.2 + b.2) - (c.2 + a.2) = b.2 - a.2 := by
      rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc, ← Rat.add_assoc b.2 (-c.2),
          Rat.add_comm b.2 (-c.2), Rat.add_assoc (-c.2) b.2 (-a.2),
          ← Rat.add_assoc c.2 (-c.2), Rat.add_comm c.2 (-c.2),
          Rat.neg_add_cancel, Rat.zero_add, ← Rat.sub_eq_add_neg]
    show posSqrt2 ((c.1 + b.1) - (c.1 + a.1)) ((c.2 + b.2) - (c.2 + a.2))
    rw [e1, e2]; exact hab
  mul_pos := fun a b ha hb => by
    have ha' : posSqrt2 a.1 a.2 := by
      simpa [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero] using ha
    have hb' : posSqrt2 b.1 b.2 := by
      simpa [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero] using hb
    show posSqrt2 ((a.1 * b.1 + 2 * a.2 * b.2) - 0) ((a.1 * b.2 + a.2 * b.1) - 0)
    simp only [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
    exact posSqrt2_mul ha' hb'

-- Explicit formula for ratCastF qSqrt2Field q = (q, 0)
private lemma ratCastF_qSqrt2 (q : Rat) : ratCastF qSqrt2Field q = (q, 0) := by
  have hnat : ∀ n : Nat, natCastF qSqrt2Field n = ((n : Rat), 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      dsimp only [natCastF]
      rw [ih]
      apply Prod.ext
      · change (n : Rat) + 1 = ((n + 1 : Nat) : Rat)
        exact (Rat.natCast_add n 1).symm
      · exact Rat.add_zero 0
  have hint : ∀ z : Int, intCastF qSqrt2Field z = ((z : Rat), 0) := by
    intro z
    cases z with
    | ofNat n => exact hnat n
    | negSucc n =>
      dsimp only [intCastF]
      rw [hnat (n + 1)]
      apply Prod.ext
      · rfl
      · exact Rat.neg_zero
  dsimp only [ratCastF]
  rw [hint q.num, hnat q.den]
  dsimp only [qSqrt2Field]
  have hd : ((q.den : Rat) * (q.den : Rat) - 2 * (0 * 0)) = (q.den : Rat) * (q.den : Rat) := by
    simp [Rat.mul_zero, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
  rw [hd]
  apply Prod.ext
  · simp only [Rat.mul_zero, Rat.zero_mul, Rat.add_zero, Rat.neg_zero]
    have hq_den_ne : (q.den : Rat) ≠ 0 := by
      intro h0
      have h1 := congrArg Rat.num h0
      exact q.den_nz (Int.ofNat.inj h1)
    have hinv : (q.den : Rat) * ((q.den : Rat) * (q.den : Rat))⁻¹ = (q.den : Rat)⁻¹ := by
      have h1 : ((q.den : Rat) * (q.den : Rat)) * ((q.den : Rat)⁻¹ * (q.den : Rat)⁻¹) = 1 := by
        rw [Rat.mul_assoc, ← Rat.mul_assoc (q.den : Rat) (q.den : Rat)⁻¹,
            Rat.mul_inv_cancel _ hq_den_ne, Rat.one_mul, Rat.mul_inv_cancel _ hq_den_ne]
      have hsq_ne : (q.den : Rat) * (q.den : Rat) ≠ 0 := by
        intro h0
        have h2 := congrArg (· * (q.den : Rat)⁻¹) h0
        rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hq_den_ne, Rat.mul_one, Rat.zero_mul] at h2
        exact hq_den_ne h2
      have h2 := congrArg (((q.den : Rat) * (q.den : Rat))⁻¹ * ·) h1
      rw [← Rat.mul_assoc, Rat.mul_comm ((q.den : Rat) * (q.den : Rat))⁻¹,
          Rat.mul_inv_cancel _ hsq_ne, Rat.one_mul, Rat.mul_one] at h2
      rw [← h2, ← Rat.mul_assoc, Rat.mul_inv_cancel _ hq_den_ne, Rat.one_mul]
    rw [hinv]
    rw [← rat_mul_den_eq_num q, Rat.mul_assoc, Rat.mul_inv_cancel _ hq_den_ne, Rat.mul_one]
  · simp [Rat.mul_zero, Rat.zero_mul, Rat.add_zero, Rat.neg_zero]

-- Concrete non-polarizable weight-2 rational pure Hodge structure over Q(sqrt 2):
-- P 2 = 1/2 * [[1 + i*sqrt2, -i], [3*i, 1 - i*sqrt2]], P 1 = 0, P 0 = conj (P 2)
private def cS (a b c d : Rat) : ComplexK qSqrt2Field := ⟨(a, b), (c, d)⟩

private def Pbad_mat (p : Fin 3) : MatC qSqrt2Field 2 2 :=
  if p.val = 2 then
    fun i j =>
      if i.val = 0 ∧ j.val = 0 then cS (1 / 2) 0 0 (1 / 2)
      else if i.val = 0 ∧ j.val = 1 then cS 0 0 (-1 / 2) 0
      else if i.val = 1 ∧ j.val = 0 then cS 0 0 (3 / 2) 0
      else cS (1 / 2) 0 0 (-1 / 2)
  else if p.val = 0 then
    fun i j =>
      if i.val = 0 ∧ j.val = 0 then cS (1 / 2) 0 0 (-1 / 2)
      else if i.val = 0 ∧ j.val = 1 then cS 0 0 (1 / 2) 0
      else if i.val = 1 ∧ j.val = 0 then cS 0 0 (-3 / 2) 0
      else cS (1 / 2) 0 0 (1 / 2)
  else matCZero qSqrt2Field 2 2

private lemma Hbad_idem : ∀ p : Fin 3, matCMul qSqrt2Field (Pbad_mat p) (Pbad_mat p) = Pbad_mat p := by
  refine fin3_forall ?_ ?_ ?_ <;> (funext i j; revert j; refine fin2_forall ?_ ?_ <;> (revert i; refine fin2_forall ?_ ?_ <;> (apply cExt qSqrt2Field <;> apply Prod.ext <;> (dsimp [matCMul, matCZero, sumFin, Pbad_mat, cAdd, cMul, cZero, cS, qSqrt2Field]; simp [Rat.div_def, Rat.add_def, Rat.mul_def, Rat.inv_def, Rat.normalize_eq] <;> decide))))

private lemma Hbad_orth_02 : matCMul qSqrt2Field (Pbad_mat 0) (Pbad_mat 2) = matCZero qSqrt2Field 2 2 := by
  funext i j; revert j; refine fin2_forall ?_ ?_ <;> (revert i; refine fin2_forall ?_ ?_ <;> (apply cExt qSqrt2Field <;> apply Prod.ext <;> (dsimp [matCMul, matCZero, sumFin, Pbad_mat, cAdd, cMul, cZero, cS, qSqrt2Field]; simp [Rat.div_def, Rat.add_def, Rat.mul_def, Rat.inv_def, Rat.normalize_eq] <;> decide)))

private lemma Hbad_orth_20 : matCMul qSqrt2Field (Pbad_mat 2) (Pbad_mat 0) = matCZero qSqrt2Field 2 2 := by
  funext i j; revert j; refine fin2_forall ?_ ?_ <;> (revert i; refine fin2_forall ?_ ?_ <;> (apply cExt qSqrt2Field <;> apply Prod.ext <;> (dsimp [matCMul, matCZero, sumFin, Pbad_mat, cAdd, cMul, cZero, cS, qSqrt2Field]; simp [Rat.div_def, Rat.add_def, Rat.mul_def, Rat.inv_def, Rat.normalize_eq] <;> decide)))

private lemma Hbad_orth : ∀ p p' : Fin 3, p ≠ p' → matCMul qSqrt2Field (Pbad_mat p) (Pbad_mat p') = matCZero qSqrt2Field 2 2 := by
  intro ⟨p, hp⟩ ⟨p', hp'⟩ hne
  match p, hp, p', hp' with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ => exact False.elim (hne rfl)
  | 0, _, 1, _ | 2, _, 1, _ => exact matCMul_zero_right _ _
  | 1, _, 0, _ | 1, _, 2, _ => exact matCMul_zero_left _ _
  | 0, _, 2, _ => exact Hbad_orth_02
  | 2, _, 0, _ => exact Hbad_orth_20

private lemma Hbad_complete : sumFin (matCZero qSqrt2Field 2 2) (matCAdd qSqrt2Field) 3 Pbad_mat = matCId qSqrt2Field 2 := by
  funext i j; revert j; refine fin2_forall ?_ ?_ <;> (revert i; refine fin2_forall ?_ ?_ <;> (apply cExt qSqrt2Field <;> apply Prod.ext <;> (dsimp [matCAdd, matCId, matCZero, sumFin, Pbad_mat, cAdd, cZero, cOne, cS, qSqrt2Field]; simp [Rat.div_def, Rat.add_def, Rat.mul_def, Rat.inv_def, Rat.normalize_eq] <;> decide)))

private lemma Hbad_conj_symm : ∀ p : Fin 3, matCConj qSqrt2Field (Pbad_mat p) = Pbad_mat ⟨2 - p.val, by omega⟩ := by
  refine fin3_forall ?_ ?_ ?_ <;> (funext i j; revert j; refine fin2_forall ?_ ?_ <;> (revert i; refine fin2_forall ?_ ?_ <;> (apply cExt qSqrt2Field <;> apply Prod.ext <;> (dsimp [matCConj, matCZero, Pbad_mat, cConj, cZero, cS, qSqrt2Field] <;> first | rfl | (simp [Rat.div_def, Rat.mul_def, Rat.inv_def, Rat.normalize_eq] <;> decide)))))

private def Hbad_weight2 : PureHodgeStructure qSqrt2Field 2 2 where
  P := Pbad_mat
  idem := Hbad_idem
  orth := Hbad_orth
  complete := Hbad_complete
  conj_symm := Hbad_conj_symm

private theorem part5_negative_witness :
    ∃ (K : OrderedFieldS) (Hbad : PureHodgeStructure K 2 2), ¬ IsPolarizable Hbad := by
  refine ⟨qSqrt2Field, Hbad_weight2, ?_⟩
  rintro ⟨Q, hQ⟩
  -- Nonzero vector v = (1, sqrt(2) + i) in H^{2,0}
  let v : VecC qSqrt2Field 2 := fun i => if i.val = 0 then cS 1 0 0 0 else cS 0 1 1 0
  have hv_in : matCVec qSqrt2Field (Hbad_weight2.P 2) v = v := by
    funext i; revert i; refine fin2_forall ?_ ?_ <;> (apply cExt qSqrt2Field <;> apply Prod.ext <;> (dsimp [matCVec, sumFin, Hbad_weight2, Pbad_mat, v, cAdd, cMul, cZero, cS, qSqrt2Field]; simp [Rat.div_def, Rat.add_def, Rat.mul_def, Rat.inv_def, Rat.normalize_eq] <;> decide))
  have hv_ne : v ≠ vecCZero qSqrt2Field 2 := by
    intro h
    have h0 := congrArg (fun z => z.re.1) (congrFun h 0)
    exact (by decide : (1 : Rat) ≠ 0) h0
  -- First HR relation: bilinearC Q v v = 0 (since 2 + 2 = 4 ≠ 2)
  have hvv : bilinearC qSqrt2Field (matQToC qSqrt2Field Q) v v = cZero qSqrt2Field :=
    hQ.hr1 2 2 (by decide) v v hv_in hv_in
  have hsym : Q 1 0 = Q 0 1 := by
    have h := hQ.symm 0 1
    dsimp only [signPowQ] at h
    rw [if_pos rfl, Rat.one_mul] at h
    exact h
  -- Expand bilinearC Q v v using ratCastF_qSqrt2
  have hQ00 : matQToC qSqrt2Field Q 0 0 = cS (Q 0 0) 0 0 0 := cExt qSqrt2Field (ratCastF_qSqrt2 _) rfl
  have hQ01 : matQToC qSqrt2Field Q 0 1 = cS (Q 0 1) 0 0 0 := cExt qSqrt2Field (ratCastF_qSqrt2 _) rfl
  have hQ10 : matQToC qSqrt2Field Q 1 0 = cS (Q 0 1) 0 0 0 := by rw [← hsym]; exact cExt qSqrt2Field (ratCastF_qSqrt2 _) rfl
  have hQ11 : matQToC qSqrt2Field Q 1 1 = cS (Q 1 1) 0 0 0 := cExt qSqrt2Field (ratCastF_qSqrt2 _) rfl
  have hexp : bilinearC qSqrt2Field (matQToC qSqrt2Field Q) v v =
      cS (Q 0 0 + Q 1 1) (Q 0 1 + Q 0 1) (Q 0 1 + Q 0 1) (Q 1 1 + Q 1 1) := by
    dsimp only [bilinearC, sumFin]
    change cAdd qSqrt2Field
      (cAdd qSqrt2Field (cZero qSqrt2Field)
        (cMul qSqrt2Field (v 0)
          (cAdd qSqrt2Field (cAdd qSqrt2Field (cZero qSqrt2Field)
            (cMul qSqrt2Field (matQToC qSqrt2Field Q 0 0) (v 0)))
            (cMul qSqrt2Field (matQToC qSqrt2Field Q 0 1) (v 1)))))
      (cMul qSqrt2Field (v 1)
        (cAdd qSqrt2Field (cAdd qSqrt2Field (cZero qSqrt2Field)
          (cMul qSqrt2Field (matQToC qSqrt2Field Q 1 0) (v 0)))
          (cMul qSqrt2Field (matQToC qSqrt2Field Q 1 1) (v 1)))) = _
    have hv0 : v 0 = cS 1 0 0 0 := rfl
    have hv1 : v 1 = cS 0 1 1 0 := rfl
    rw [hQ00, hQ01, hQ10, hQ11, hv0, hv1]
    apply cExt qSqrt2Field <;> apply Prod.ext <;>
      dsimp only [cAdd, cMul, cZero, cS, qSqrt2Field] <;>
      simp only [Rat.zero_add, Rat.add_zero, Rat.zero_mul, Rat.mul_zero,
                 Rat.one_mul, Rat.mul_one, Rat.neg_zero]
    · have h21 : (2 : Rat) * Q 1 1 + -(Q 1 1) = Q 1 1 := by
        rw [rat_two_eq_one_add_one, Rat.add_mul, Rat.one_mul, Rat.add_assoc,
            Rat.add_comm (Q 1 1) (-(Q 1 1)), Rat.neg_add_cancel, Rat.add_zero]
      rw [h21]
  rw [hexp] at hvv
  have hQ01_0 : Q 0 1 = 0 := by
    have h := congrArg (fun z => z.im.1) hvv
    dsimp only [cS, cZero, qSqrt2Field] at h
    have h2 : (2 : Rat) * Q 0 1 = 0 := by
      have h2d : (2 : Rat) = 1 + 1 := rat_two_eq_one_add_one
      rw [h2d, Rat.add_mul, Rat.one_mul]; exact h
    have h3 := congrArg ((1 / 2 : Rat) * ·) h2
    rw [← Rat.mul_assoc, rat_half_mul_two, Rat.one_mul, Rat.mul_zero] at h3
    exact h3
  have hQ11_0 : Q 1 1 = 0 := by
    have h := congrArg (fun z => z.im.2) hvv
    dsimp only [cS, cZero, qSqrt2Field] at h
    have h2 : (2 : Rat) * Q 1 1 = 0 := by
      have h2d : (2 : Rat) = 1 + 1 := rat_two_eq_one_add_one
      rw [h2d, Rat.add_mul, Rat.one_mul]; exact h
    have h3 := congrArg ((1 / 2 : Rat) * ·) h2
    rw [← Rat.mul_assoc, rat_half_mul_two, Rat.one_mul, Rat.mul_zero] at h3
    exact h3
  have hQ00_0 : Q 0 0 = 0 := by
    have h := congrArg (fun z => z.re.1) hvv
    dsimp only [cS, cZero, qSqrt2Field] at h
    rw [hQ11_0, Rat.add_zero] at h
    exact h
  -- Therefore Q = 0, contradicting hr2!
  have hQ_zero : matQToC qSqrt2Field Q = matCZero qSqrt2Field 2 2 := by
    funext i j; revert j; refine fin2_forall ?_ ?_ <;> (revert i; refine fin2_forall ?_ ?_)
    · rw [hQ00, hQ00_0]; rfl
    · rw [hQ10, hQ01_0]; rfl
    · rw [hQ01, hQ01_0]; rfl
    · rw [hQ11, hQ11_0]; rfl
  have hpos := (hQ.hr2 2 v hv_in hv_ne).1
  have hbil0 : bilinearC qSqrt2Field (matQToC qSqrt2Field Q) v (vecCConj qSqrt2Field v) = cZero qSqrt2Field := by
    rw [hQ_zero]
    dsimp only [bilinearC, matCZero]
    apply sumFin_zero_all (cZero_add qSqrt2Field _)
    intro i
    rw [sumFin_zero_all (cZero_add qSqrt2Field _) _ (fun _ => cZero_mul qSqrt2Field _), cMul_zero]
  rw [hbil0, cMul_zero] at hpos
  exact qSqrt2Field.lt_irrefl qSqrt2Field.zero hpos

end OMA.S_mo_134362

theorem OMA.solution : type_of% @OMA.S_mo_134362.main :=
  ⟨fun _ _ _ _ _ _ _ L Qs hQs => OMA.S_mo_134362.part1_lefschetz L Qs hQs,
   fun _ _ _ _ _ _ hQ _ _ hSub =>
     ⟨OMA.S_mo_134362.part2_substructure hQ hSub,
      fun v hv => OMA.S_mo_134362.part3_weil_pos hQ v hv,
      OMA.S_mo_134362.part3_splitting hQ hSub⟩,
   OMA.S_mo_134362.part4_positive_witness,
   OMA.S_mo_134362.part5_negative_witness⟩
