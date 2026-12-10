import OMAStatements.S_mo_244082

namespace OMA.S_mo_244082

-- ============================================================================
-- Section 1: Basic Char7Field Algebra
-- ============================================================================

private lemma add_zero (K : Char7Field) (a : K.E) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private lemma add_right_neg (K : Char7Field) (a : K.E) : K.add a (K.neg a) = K.zero := by
  rw [K.add_comm, K.add_left_neg]

private lemma mul_one (K : Char7Field) (a : K.E) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private lemma add_mul (K : Char7Field) (a b c : K.E) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.mul_add, K.mul_comm c a, K.mul_comm c b]

private lemma add_left_cancel (K : Char7Field) {a b c : K.E}
    (h : K.add a b = K.add a c) : b = c := by
  calc b = K.add K.zero b := (K.zero_add b).symm
    _ = K.add (K.add (K.neg a) a) b := by rw [K.add_left_neg]
    _ = K.add (K.neg a) (K.add a b) := K.add_assoc _ _ _
    _ = K.add (K.neg a) (K.add a c) := by rw [h]
    _ = K.add (K.add (K.neg a) a) c := (K.add_assoc _ _ _).symm
    _ = K.add K.zero c := by rw [K.add_left_neg]
    _ = c := K.zero_add c

private lemma mul_zero (K : Char7Field) (a : K.E) : K.mul a K.zero = K.zero := by
  apply add_left_cancel K (a := K.mul a K.zero)
  rw [← K.mul_add, K.zero_add, add_zero]

private lemma zero_mul (K : Char7Field) (a : K.E) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, mul_zero]

private lemma neg_eq_of_add_eq_zero (K : Char7Field) {a b : K.E}
    (h : K.add a b = K.zero) : b = K.neg a := by
  apply add_left_cancel K (a := a)
  rw [h, add_right_neg]

private lemma mul_neg (K : Char7Field) (a b : K.E) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply neg_eq_of_add_eq_zero K
  rw [← K.mul_add, add_right_neg, mul_zero]

private lemma neg_mul (K : Char7Field) (a b : K.E) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, mul_neg, K.mul_comm]

private lemma neg_neg (K : Char7Field) (a : K.E) : K.neg (K.neg a) = a := by
  symm
  exact neg_eq_of_add_eq_zero K (K.add_left_neg a)

private lemma neg_zero (K : Char7Field) : K.neg K.zero = K.zero := by
  symm
  exact neg_eq_of_add_eq_zero K (K.zero_add K.zero)

private lemma neg_add (K : Char7Field) (a b : K.E) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  symm
  apply neg_eq_of_add_eq_zero K
  calc K.add (K.add a b) (K.add (K.neg a) (K.neg b))
      = K.add a (K.add b (K.add (K.neg a) (K.neg b))) := K.add_assoc _ _ _
    _ = K.add a (K.add (K.neg a) (K.add b (K.neg b))) := by
        rw [← K.add_assoc b, K.add_comm b (K.neg a), K.add_assoc]
    _ = K.add a (K.add (K.neg a) K.zero) := by rw [add_right_neg]
    _ = K.add a (K.neg a) := by rw [add_zero]
    _ = K.zero := add_right_neg K a

private lemma neg_one_ne_zero (K : Char7Field) : K.neg K.one ≠ K.zero := by
  intro h
  have h1 := congrArg K.neg h
  rw [neg_neg, neg_zero] at h1
  exact K.one_ne_zero h1

private lemma inv_mul_cancel (K : Char7Field) (a : K.E) (ha : a ≠ K.zero) :
    K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm, K.mul_inv_cancel a ha]

private lemma mul_ne_zero (K : Char7Field) {a b : K.E}
    (ha : a ≠ K.zero) (hb : b ≠ K.zero) : K.mul a b ≠ K.zero := by
  intro hab
  have h1 : b = K.zero := by
    calc b = K.mul K.one b := (K.one_mul b).symm
      _ = K.mul (K.mul (K.inv a) a) b := by rw [inv_mul_cancel K a ha]
      _ = K.mul (K.inv a) (K.mul a b) := K.mul_assoc _ _ _
      _ = K.mul (K.inv a) K.zero := by rw [hab]
      _ = K.zero := mul_zero K _
  exact hb h1

private lemma inv_ne_zero (K : Char7Field) {a : K.E} (ha : a ≠ K.zero) : K.inv a ≠ K.zero := by
  intro h
  have h1 := K.mul_inv_cancel a ha
  rw [h, mul_zero] at h1
  exact K.one_ne_zero h1.symm

private lemma powK_zero (K : Char7Field) (a : K.E) : powK K a 0 = K.one := rfl
private lemma powK_one (K : Char7Field) (a : K.E) : powK K a 1 = a := K.one_mul a
private lemma powK_succ (K : Char7Field) (a : K.E) (n : Nat) :
    powK K a (n + 1) = K.mul (powK K a n) a := rfl

private lemma powK_add (K : Char7Field) (a : K.E) (m n : Nat) :
    powK K a (m + n) = K.mul (powK K a m) (powK K a n) := by
  induction n with
  | zero => rw [Nat.add_zero, powK_zero, mul_one]
  | succ k ih => rw [Nat.add_succ, powK_succ, powK_succ, ih, K.mul_assoc]

private lemma powK_mul (K : Char7Field) (a b : K.E) (n : Nat) :
    powK K (K.mul a b) n = K.mul (powK K a n) (powK K b n) := by
  induction n with
  | zero => rw [powK_zero, powK_zero, powK_zero, K.one_mul]
  | succ k ih =>
    rw [powK_succ, powK_succ, powK_succ, ih]
    calc K.mul (K.mul (powK K a k) (powK K b k)) (K.mul a b)
        = K.mul (powK K a k) (K.mul (powK K b k) (K.mul a b)) := K.mul_assoc _ _ _
      _ = K.mul (powK K a k) (K.mul a (K.mul (powK K b k) b)) := by
          rw [← K.mul_assoc (powK K b k) a b, K.mul_comm (powK K b k) a, K.mul_assoc]
      _ = K.mul (K.mul (powK K a k) a) (K.mul (powK K b k) b) := (K.mul_assoc _ _ _).symm

private lemma powK_pow (K : Char7Field) (a : K.E) (m n : Nat) :
    powK K (powK K a m) n = powK K a (m * n) := by
  induction n with
  | zero => rw [Nat.mul_zero, powK_zero, powK_zero]
  | succ k ih => rw [Nat.mul_succ, powK_succ, ih, powK_add]

private lemma powK_ne_zero (K : Char7Field) {a : K.E} (ha : a ≠ K.zero) (n : Nat) :
    powK K a n ≠ K.zero := by
  induction n with
  | zero => exact K.one_ne_zero
  | succ k ih => exact mul_ne_zero K ih ha

private lemma powK_inv (K : Char7Field) {a : K.E} (ha : a ≠ K.zero) (n : Nat) :
    powK K (K.inv a) n = K.inv (powK K a n) := by
  have hne := powK_ne_zero K ha n
  have hmul : K.mul (powK K a n) (powK K (K.inv a) n) = K.one := by
    rw [← powK_mul, K.mul_inv_cancel a ha]
    clear hne
    induction n with
    | zero => rfl
    | succ k ih => rw [powK_succ, ih, K.one_mul]
  calc powK K (K.inv a) n
      = K.mul K.one (powK K (K.inv a) n) := (K.one_mul _).symm
    _ = K.mul (K.mul (K.inv (powK K a n)) (powK K a n)) (powK K (K.inv a) n) := by
        rw [inv_mul_cancel K _ hne]
    _ = K.mul (K.inv (powK K a n)) (K.mul (powK K a n) (powK K (K.inv a) n)) := K.mul_assoc _ _ _
    _ = K.mul (K.inv (powK K a n)) K.one := by rw [hmul]
    _ = K.inv (powK K a n) := mul_one K _

private lemma zero_powK (K : Char7Field) (n : Nat) (hn : n ≥ 1) :
    powK K K.zero n = K.zero := by
  cases n with
  | zero => omega
  | succ k => rw [powK_succ, mul_zero]

private lemma ofNatK_3 (K : Char7Field) :
    ofNatK K 3 = K.add (K.add K.one K.one) K.one := by
  dsimp only [ofNatK]; rw [K.zero_add]

-- ============================================================================
-- Section 2: Part 1 — General Degree-Multiplicity Constraint
-- ============================================================================

private lemma sumNat_ones (n : Nat) (f : Fin n → Nat) (hf : ∀ i, f i = 1) :
    sumNat n f = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [sumNat]
    rw [ih (fun i => f i.castSucc) (fun i => hf i.castSucc), hf ⟨k, Nat.lt_succ_self k⟩]

private theorem part1_degree_multiplicity
    (g n : Nat) (mult : Fin n → Nat)
    (_hpos : ∀ i, mult i ≥ 1)
    (hsum : sumNat n mult = 2 * g - 2) :
    (g ≥ 2 → n ≥ 1) ∧ ((∀ i, mult i = 1) → n = 2 * g - 2) := by
  constructor
  · intro hg
    cases n with
    | zero => dsimp only [sumNat] at hsum; omega
    | succ k => omega
  · intro hones
    rw [sumNat_ones n mult hones] at hsum
    exact hsum

-- ============================================================================
-- Section 3: Part 2a — Smooth Projective Atlas & Exact alpha_7-Torsor Gluing
-- ============================================================================

private lemma part2a_smooth_at_infty (K : Char7Field) :
    dg_dt K K.zero K.zero ≠ K.zero := by
  dsimp only [dg_dt]
  rw [zero_powK K 2 (by omega), zero_mul, mul_zero, add_zero]
  exact K.one_ne_zero

private lemma one_sub_cube_identity (K : Char7Field) (u : K.E) :
    K.add K.one (K.neg (powK K (K.add K.one (K.neg u)) 3)) =
    K.mul u (K.add (ofNatK K 3) (K.add (K.neg (K.mul (ofNatK K 3) u)) (powK K u 2))) := by
  have hu2 : K.mul u u = powK K u 2 := by rw [powK_succ, powK_one]
  have hu3 : K.mul (powK K u 2) u = powK K u 3 := rfl
  have hu3' : K.mul u (powK K u 2) = powK K u 3 := by rw [K.mul_comm]; rfl
  have h2 : powK K (K.add K.one (K.neg u)) 2 =
      K.add (K.add K.one (K.neg (K.add u u))) (powK K u 2) := by
    rw [powK_succ, powK_one, K.mul_add, add_mul, add_mul, K.one_mul, mul_one,
        neg_mul, mul_neg, K.one_mul, mul_neg, neg_neg, hu2, neg_add, K.add_assoc, ← K.add_assoc (K.neg u), ← K.add_assoc K.one]
  have h3 : powK K (K.add K.one (K.neg u)) 3 =
      K.add (K.add K.one (K.neg (K.mul (ofNatK K 3) u)))
            (K.add (K.mul (ofNatK K 3) (powK K u 2)) (K.neg (powK K u 3))) := by
    rw [powK_succ, h2, K.mul_add, mul_one, mul_neg, add_mul, add_mul,
        K.one_mul, neg_mul, add_mul, hu2, hu3,
        neg_add, neg_add, neg_add, neg_neg,
        ofNatK_3, add_mul, add_mul, K.one_mul, add_mul, add_mul, K.one_mul,
        neg_add, neg_add]
    have hre1 : ∀ a b c d : K.E,
        K.add (K.add a b) (K.add c d) = K.add (K.add a c) (K.add b d) := by
      intro a b c d
      rw [K.add_assoc a b, ← K.add_assoc b c d, K.add_comm b c, K.add_assoc c b d, ← K.add_assoc]
    calc K.add (K.add (K.add K.one (K.add (K.neg u) (K.neg u))) (powK K u 2))
               (K.add (K.add (K.neg u) (K.add (powK K u 2) (powK K u 2))) (K.neg (powK K u 3)))
        = K.add (K.add (K.add K.one (K.add (K.neg u) (K.neg u))) (K.add (K.neg u) (K.add (powK K u 2) (powK K u 2))))
                (K.add (powK K u 2) (K.neg (powK K u 3))) := hre1 _ _ _ _
      _ = K.add (K.add (K.add K.one (K.add (K.add (K.neg u) (K.neg u)) (K.neg u))) (K.add (powK K u 2) (powK K u 2)))
                (K.add (powK K u 2) (K.neg (powK K u 3))) := by
          rw [K.add_assoc K.one (K.add (K.neg u) (K.neg u)),
              ← K.add_assoc (K.add (K.neg u) (K.neg u)) (K.neg u),
              ← K.add_assoc K.one]
      _ = K.add (K.add K.one (K.add (K.add (K.neg u) (K.neg u)) (K.neg u)))
                (K.add (K.add (K.add (powK K u 2) (powK K u 2)) (powK K u 2)) (K.neg (powK K u 3))) := by
          rw [K.add_assoc (K.add K.one _), ← K.add_assoc (K.add (powK K u 2) (powK K u 2))]
  rw [h3, neg_add, neg_add, neg_add, neg_neg, neg_neg]
  calc K.add K.one
        (K.add (K.add (K.neg K.one) (K.mul (ofNatK K 3) u))
               (K.add (K.neg (K.mul (ofNatK K 3) (powK K u 2))) (powK K u 3)))
      = K.add (K.add K.one (K.add (K.neg K.one) (K.mul (ofNatK K 3) u)))
              (K.add (K.neg (K.mul (ofNatK K 3) (powK K u 2))) (powK K u 3)) := (K.add_assoc _ _ _).symm
    _ = K.add (K.add (K.add K.one (K.neg K.one)) (K.mul (ofNatK K 3) u))
              (K.add (K.neg (K.mul (ofNatK K 3) (powK K u 2))) (powK K u 3)) := by rw [← K.add_assoc K.one]
    _ = K.add (K.mul (ofNatK K 3) u)
              (K.add (K.neg (K.mul (ofNatK K 3) (powK K u 2))) (powK K u 3)) := by rw [add_right_neg, K.zero_add]
    _ = K.mul u (K.add (ofNatK K 3) (K.add (K.neg (K.mul (ofNatK K 3) u)) (powK K u 2))) := by
        rw [K.mul_add, K.mul_add, mul_neg, K.mul_comm u (ofNatK K 3),
            ← K.mul_assoc u (ofNatK K 3) u, K.mul_comm u (ofNatK K 3), K.mul_assoc (ofNatK K 3) u u,
            hu3', hu2]

private lemma part2a_gluing (K : Char7Field) (x y : K.E)
    (hy2 : K.mul y y = K.add (powK K x 7) (K.neg x))
    (hx : x ≠ K.zero) (hy : y ≠ K.zero) :
    let s := K.mul (powK K x 3) (K.inv y)
    let t := K.inv x
    inftyCurveEq K s t = K.zero ∧
    K.add y (K.neg (f1Infty K s t)) = powK K (K.mul y (K.inv (powK K x 3))) 7 := by
  intro s t
  have hx7 : powK K x 7 ≠ K.zero := powK_ne_zero K hx 7
  have hx6 : powK K x 6 ≠ K.zero := powK_ne_zero K hx 6
  have hx3 : powK K x 3 ≠ K.zero := powK_ne_zero K hx 3
  have hy2_ne : K.mul y y ≠ K.zero := mul_ne_zero K hy hy
  have ht6 : powK K t 6 = K.inv (powK K x 6) := powK_inv K hx 6
  have ht12 : powK K t 12 = powK K (powK K t 6) 2 := by rw [powK_pow]
  -- Key identity: 1 - t^6 = y^2 * x^{-7}
  have h1mt6 : K.add K.one (K.neg (powK K t 6)) = K.mul (K.mul y y) (K.inv (powK K x 7)) := by
    rw [hy2, add_mul, K.mul_inv_cancel _ hx7, neg_mul]
    have hx_inv7 : K.mul x (K.inv (powK K x 7)) = K.inv (powK K x 6) := by
      have h7 : powK K x 7 = K.mul (powK K x 6) x := rfl
      calc K.mul x (K.inv (powK K x 7))
          = K.mul K.one (K.mul x (K.inv (powK K x 7))) := (K.one_mul _).symm
        _ = K.mul (K.mul (K.inv (powK K x 6)) (powK K x 6)) (K.mul x (K.inv (powK K x 7))) := by
            rw [inv_mul_cancel K _ hx6]
        _ = K.mul (K.inv (powK K x 6)) (K.mul (K.mul (powK K x 6) x) (K.inv (powK K x 7))) := by
            rw [K.mul_assoc, K.mul_assoc]
        _ = K.mul (K.inv (powK K x 6)) K.one := by rw [← h7, K.mul_inv_cancel _ hx7]
        _ = K.inv (powK K x 6) := mul_one K _
    rw [hx_inv7, ht6]
  -- First conjunct: inftyCurveEq K s t = 0
  have hs2 : powK K s 2 = K.mul (powK K x 6) (K.inv (K.mul y y)) := by
    dsimp only [s]
    rw [powK_mul, powK_pow, powK_inv K hy 2, show powK K y 2 = K.mul y y by rw [powK_succ, powK_one]]
  have hst : K.mul (powK K s 2) (K.add K.one (K.neg (powK K t 6))) = t := by
    rw [hs2, h1mt6]
    have h67 : K.mul (powK K x 6) (K.inv (powK K x 7)) = t := by
      have h7 : powK K x 7 = K.mul (powK K x 6) x := rfl
      calc K.mul (powK K x 6) (K.inv (powK K x 7))
          = K.mul (K.mul (powK K x 6) (K.inv (powK K x 7))) K.one := (mul_one K _).symm
        _ = K.mul (K.mul (powK K x 6) (K.inv (powK K x 7))) (K.mul x t) := by
            rw [K.mul_inv_cancel x hx]
        _ = K.mul (K.mul (K.mul (powK K x 6) x) (K.inv (powK K x 7))) t := by
            rw [K.mul_assoc (powK K x 6), ← K.mul_assoc (K.inv (powK K x 7)) x t,
                K.mul_comm (K.inv (powK K x 7)) x, K.mul_assoc x, ← K.mul_assoc (powK K x 6), ← K.mul_assoc]
        _ = K.mul K.one t := by rw [← h7, K.mul_inv_cancel _ hx7]
        _ = t := K.one_mul t
    calc K.mul (K.mul (powK K x 6) (K.inv (K.mul y y))) (K.mul (K.mul y y) (K.inv (powK K x 7)))
        = K.mul (powK K x 6) (K.mul (K.mul (K.inv (K.mul y y)) (K.mul y y)) (K.inv (powK K x 7))) := by
            rw [K.mul_assoc, ← K.mul_assoc (K.inv (K.mul y y))]
      _ = K.mul (powK K x 6) (K.inv (powK K x 7)) := by rw [inv_mul_cancel K _ hy2_ne, K.one_mul]
      _ = t := h67
  constructor
  · dsimp only [inftyCurveEq]; rw [hst, add_right_neg]
  · -- Second conjunct: y - f1(s, t) = (y / x^3)^7
    -- Step 1: s * t^2 * (1 - t^6) = y * t^6
    have hst2 : K.mul (K.mul s (powK K t 2)) (K.add K.one (K.neg (powK K t 6))) =
        K.mul y (powK K t 6) := by
      rw [h1mt6, ht6]
      dsimp only [s, t]
      rw [powK_inv K hx 2]
      have hx3_inv2 : K.mul (powK K x 3) (K.inv (powK K x 2)) = x := by
        have h3 : powK K x 3 = K.mul (powK K x 2) x := rfl
        rw [h3, K.mul_comm (powK K x 2) x, K.mul_assoc, K.mul_inv_cancel _ (powK_ne_zero K hx 2), mul_one]
      have hx_inv7 : K.mul x (K.inv (powK K x 7)) = K.inv (powK K x 6) := by
        have h7 : powK K x 7 = K.mul (powK K x 6) x := rfl
        calc K.mul x (K.inv (powK K x 7))
            = K.mul K.one (K.mul x (K.inv (powK K x 7))) := (K.one_mul _).symm
          _ = K.mul (K.mul (K.inv (powK K x 6)) (powK K x 6)) (K.mul x (K.inv (powK K x 7))) := by
              rw [inv_mul_cancel K _ hx6]
          _ = K.mul (K.inv (powK K x 6)) (K.mul (K.mul (powK K x 6) x) (K.inv (powK K x 7))) := by
              rw [K.mul_assoc, K.mul_assoc]
          _ = K.mul (K.inv (powK K x 6)) K.one := by rw [← h7, K.mul_inv_cancel _ hx7]
          _ = K.inv (powK K x 6) := mul_one K _
      have hy_cancel : K.mul (K.inv y) (K.mul y y) = y := by
        rw [← K.mul_assoc, inv_mul_cancel K y hy, K.one_mul]
      calc K.mul (K.mul (K.mul (powK K x 3) (K.inv y)) (K.inv (powK K x 2)))
                 (K.mul (K.mul y y) (K.inv (powK K x 7)))
          = K.mul (K.mul (K.mul (powK K x 3) (K.inv (powK K x 2))) (K.inv y))
                  (K.mul (K.mul y y) (K.inv (powK K x 7))) := by
              rw [K.mul_assoc (powK K x 3), K.mul_comm (K.inv y) (K.inv (powK K x 2)), ← K.mul_assoc (powK K x 3)]
        _ = K.mul (K.mul x (K.inv y)) (K.mul (K.mul y y) (K.inv (powK K x 7))) := by rw [hx3_inv2]
        _ = K.mul x (K.mul (K.mul (K.inv y) (K.mul y y)) (K.inv (powK K x 7))) := by
              rw [K.mul_assoc, ← K.mul_assoc (K.inv y)]
        _ = K.mul x (K.mul y (K.inv (powK K x 7))) := by rw [hy_cancel]
        _ = K.mul y (K.mul x (K.inv (powK K x 7))) := by
              rw [← K.mul_assoc, K.mul_comm x y, K.mul_assoc]
        _ = K.mul y (K.inv (powK K x 6)) := by rw [hx_inv7]
    -- Step 2: (y / x^3)^7 = y * (1 - t^6)^3
    have hpow7 : powK K (K.mul y (K.inv (powK K x 3))) 7 =
        K.mul y (powK K (K.add K.one (K.neg (powK K t 6))) 3) := by
      rw [h1mt6, powK_mul, powK_mul, powK_inv K hx3 7, powK_pow,
          powK_inv K hx7 3, powK_pow]
      have hy7 : powK K y 7 = K.mul y (powK K (K.mul y y) 3) := by
        rw [show K.mul y y = powK K y 2 by rw [powK_succ, powK_one],
            powK_pow, show (7 : Nat) = 1 + 2 * 3 from rfl, powK_add, powK_one]
      rw [hy7, K.mul_assoc]
    -- Step 3: f1Infty K s t = y - (y / x^3)^7
    have hf1_eq : f1Infty K s t =
        K.add y (K.neg (powK K (K.mul y (K.inv (powK K x 3))) 7)) := by
      dsimp only [f1Infty]
      rw [← K.mul_assoc (K.mul s (powK K t 2)), hst2, ht12, K.mul_assoc,
          ← one_sub_cube_identity K (powK K t 6), K.mul_add, mul_one, mul_neg, ← hpow7]
    rw [hf1_eq, neg_add, neg_neg, ← K.add_assoc, add_right_neg, K.zero_add]

-- ============================================================================
-- Section 4: Part 2b — Birational Non-Triviality via 7-Adic Valuation at x = 0
-- ============================================================================

private lemma polyCoeff_add (K : Char7Field) (p q : List K.E) (n : Nat) :
    polyCoeff K (polyAdd K p q) n = K.add (polyCoeff K p n) (polyCoeff K q n) := by
  induction p generalizing q n with
  | nil => dsimp only [polyAdd, polyCoeff]; rw [K.zero_add]
  | cons a p ih =>
    cases q with
    | nil => dsimp only [polyAdd, polyCoeff]; rw [add_zero]
    | cons b q =>
      cases n with
      | zero => rfl
      | succ m => exact ih q m

private lemma polyCoeff_scale (K : Char7Field) (c : K.E) (p : List K.E) (n : Nat) :
    polyCoeff K (polyScale K c p) n = K.mul c (polyCoeff K p n) := by
  induction p generalizing n with
  | nil => dsimp only [polyScale, polyCoeff]; rw [mul_zero]
  | cons a p ih =>
    cases n with
    | zero => rfl
    | succ m => exact ih m

private lemma polyCoeff_mul_lt (K : Char7Field) (p q : List K.E) (k l : Nat)
    (hp : ∀ i < k, polyCoeff K p i = K.zero)
    (hq : ∀ j < l, polyCoeff K q j = K.zero) :
    ∀ m < k + l, polyCoeff K (polyMul K p q) m = K.zero := by
  induction p generalizing k with
  | nil => intro m _; rfl
  | cons a p ih =>
    intro m hm
    dsimp only [polyMul]
    rw [polyCoeff_add, polyCoeff_scale]
    cases k with
    | zero =>
      have hqm : polyCoeff K q m = K.zero := hq m (by omega)
      rw [hqm, mul_zero, K.zero_add]
      cases m with
      | zero => rfl
      | succ m' => exact ih 0 (fun _ hi => by omega) m' (by omega)
    | succ k' =>
      have ha : a = K.zero := hp 0 (by omega)
      rw [ha, zero_mul, K.zero_add]
      cases m with
      | zero => rfl
      | succ m' => exact ih k' (fun i hi => hp (i + 1) (by omega)) m' (by omega)

private lemma polyCoeff_mul_eq (K : Char7Field) (p q : List K.E) (k l : Nat)
    (hp : ∀ i < k, polyCoeff K p i = K.zero)
    (hq : ∀ j < l, polyCoeff K q j = K.zero) :
    polyCoeff K (polyMul K p q) (k + l) = K.mul (polyCoeff K p k) (polyCoeff K q l) := by
  induction p generalizing k with
  | nil => dsimp only [polyMul, polyCoeff]; rw [zero_mul]
  | cons a p ih =>
    dsimp only [polyMul]
    rw [polyCoeff_add, polyCoeff_scale]
    cases k with
    | zero =>
      rw [Nat.zero_add]
      have hrest : polyCoeff K (K.zero :: polyMul K p q) l = K.zero := by
        cases l with
        | zero => rfl
        | succ l' => exact polyCoeff_mul_lt K p q 0 (l' + 1) (fun _ hi => by omega) hq l' (by omega)
      rw [hrest, add_zero]
      rfl
    | succ k' =>
      have ha : a = K.zero := hp 0 (by omega)
      rw [ha, zero_mul, K.zero_add]
      have hidx : k' + 1 + l = (k' + l) + 1 := by omega
      rw [hidx]
      dsimp only [polyCoeff]
      exact ih k' (fun i hi => hp (i + 1) (by omega))

private def HasMinCoeff (K : Char7Field) (p : List K.E) (k : Nat) : Prop :=
  (∀ i < k, polyCoeff K p i = K.zero) ∧ polyCoeff K p k ≠ K.zero

private lemma hasMinCoeff_unique (K : Char7Field) {p : List K.E} {k l : Nat}
    (hk : HasMinCoeff K p k) (hl : HasMinCoeff K p l) : k = l := by
  by_cases hlt : k < l
  · exfalso; exact hk.2 (hl.1 k hlt)
  · by_cases hgt : l < k
    · exfalso; exact hl.2 (hk.1 l hgt)
    · omega

private lemma hasMinCoeff_mul (K : Char7Field) {p q : List K.E} {k l : Nat}
    (hp : HasMinCoeff K p k) (hq : HasMinCoeff K q l) :
    HasMinCoeff K (polyMul K p q) (k + l) := by
  refine ⟨polyCoeff_mul_lt K p q k l hp.1 hq.1, ?_⟩
  rw [polyCoeff_mul_eq K p q k l hp.1 hq.1]
  exact mul_ne_zero K hp.2 hq.2

private lemma hasMinCoeff_pow (K : Char7Field) {p : List K.E} {k : Nat}
    (hp : HasMinCoeff K p k) (n : Nat) :
    HasMinCoeff K (polyPow K p n) (n * k) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul]
    exact ⟨fun _ hi => by omega, K.one_ne_zero⟩
  | succ m ih =>
    rw [Nat.succ_mul]
    exact hasMinCoeff_mul K ih hp

private lemma exists_minCoeff_le (K : Char7Field) (p : List K.E) :
    ∀ n, (∃ i ≤ n, polyCoeff K p i ≠ K.zero) → ∃ k, HasMinCoeff K p k := by
  intro n
  induction n with
  | zero =>
    rintro ⟨i, hi, hne⟩
    have hi0 : i = 0 := by omega
    subst hi0
    exact ⟨0, fun _ h => by omega, hne⟩
  | succ m ih =>
    rintro ⟨i, hi, hne⟩
    by_cases h : ∃ j ≤ m, polyCoeff K p j ≠ K.zero
    · exact ih h
    · have him : i = m + 1 := by
        by_cases hle : i ≤ m
        · exfalso; exact h ⟨i, hle, hne⟩
        · omega
      subst him
      refine ⟨m + 1, ?_, hne⟩
      intro j hj
      by_cases hjz : polyCoeff K p j = K.zero
      · exact hjz
      · exfalso; exact h ⟨j, by omega, hjz⟩

private lemma exists_minCoeff (K : Char7Field) (p : List K.E) (n : Nat)
    (hn : polyCoeff K p n ≠ K.zero) : ∃ k, HasMinCoeff K p k :=
  exists_minCoeff_le K p n ⟨n, Nat.le_refl n, hn⟩

private lemma polyCoeff_mul_zero_left (K : Char7Field) (p q : List K.E)
    (hp : ∀ i, polyCoeff K p i = K.zero) :
    ∀ m, polyCoeff K (polyMul K p q) m = K.zero := by
  intro m
  exact polyCoeff_mul_lt K p q (m + 1) 0 (fun i _ => hp i) (fun _ hj => by omega) m (by omega)

private lemma part2b_nontrivial (K : Char7Field) (r q : List K.E)
    (hqne : ∃ i, polyCoeff K q i ≠ K.zero) :
    polyMul K (polyPow K r 7) (polyPow K (x7SubXPoly K) 3) ≠ polyPow K q 7 := by
  rcases hqne with ⟨i, hi⟩
  rcases exists_minCoeff K q i hi with ⟨l, hql⟩
  have hq7 : HasMinCoeff K (polyPow K q 7) (7 * l) := hasMinCoeff_pow K hql 7
  have hx7 : HasMinCoeff K (x7SubXPoly K) 1 := by
    refine ⟨fun j hj => ?_, neg_one_ne_zero K⟩
    have hj0 : j = 0 := by omega
    subst hj0; rfl
  have hx7_3 : HasMinCoeff K (polyPow K (x7SubXPoly K) 3) 3 := hasMinCoeff_pow K hx7 3
  intro heq
  by_cases hr : ∃ j, polyCoeff K r j ≠ K.zero
  · rcases hr with ⟨j, hj⟩
    rcases exists_minCoeff K r j hj with ⟨k, hrk⟩
    have hr7 : HasMinCoeff K (polyPow K r 7) (7 * k) := hasMinCoeff_pow K hrk 7
    have hlhs : HasMinCoeff K (polyMul K (polyPow K r 7) (polyPow K (x7SubXPoly K) 3)) (7 * k + 3) :=
      hasMinCoeff_mul K hr7 hx7_3
    rw [heq] at hlhs
    have hkl := hasMinCoeff_unique K hlhs hq7
    omega
  · have hrz : ∀ j, polyCoeff K r j = K.zero := by
      intro j
      by_cases hj : polyCoeff K r j = K.zero
      · exact hj
      · exfalso; exact hr ⟨j, hj⟩
    have hr7z : ∀ m, polyCoeff K (polyPow K r 7) m = K.zero := fun m =>
      polyCoeff_mul_lt K (polyPow K r 6) r 0 (m + 1) (fun _ hi => by omega) (fun j _ => hrz j) m (by omega)
    have hmulz : ∀ m, polyCoeff K (polyMul K (polyPow K r 7) (polyPow K (x7SubXPoly K) 3)) m = K.zero :=
      polyCoeff_mul_zero_left K _ _ hr7z
    rw [heq] at hmulz
    exact hq7.2 (hmulz (7 * l))

-- ============================================================================
-- Section 5: Part 2c — Exact Singular Locus S = {infty}
-- ============================================================================

private lemma part2c_singular_locus (K : Char7Field) (P : CurvePoint K) :
    IsSingularOnY K P ↔ P = .infty := by
  cases P with
  | affine x y heq =>
    constructor
    · intro hsing
      exfalso
      apply hsing
      left
      rw [K.one_mul, mul_zero, neg_zero, add_zero]
      exact neg_one_ne_zero K
    · intro h; cases h
  | infty =>
    constructor
    · intro _; rfl
    · intro _
      dsimp only [IsSingularOnY, IsRank2, df1_ds, df1_dt]
      rw [zero_powK K 2 (by omega), zero_mul, zero_mul, neg_zero]
      rintro (h | h | h)
      · rw [mul_zero, mul_zero, neg_zero, add_zero] at h; exact h rfl
      · rw [mul_zero, mul_zero, neg_zero, add_zero] at h; exact h rfl
      · rw [mul_zero, mul_zero, neg_zero, add_zero] at h; exact h rfl

-- ============================================================================
-- Section 6: Part 3 — Concrete Field F_7
-- ============================================================================

private def f7Inv : Fin 7 → Fin 7
  | ⟨0, _⟩ => ⟨0, by omega⟩
  | ⟨1, _⟩ => ⟨1, by omega⟩
  | ⟨2, _⟩ => ⟨4, by omega⟩
  | ⟨3, _⟩ => ⟨5, by omega⟩
  | ⟨4, _⟩ => ⟨2, by omega⟩
  | ⟨5, _⟩ => ⟨3, by omega⟩
  | ⟨6, _⟩ => ⟨6, by omega⟩

private def F7 : Char7Field where
  E := Fin 7
  zero := ⟨0, by omega⟩
  one := ⟨1, by omega⟩
  add := fun a b => ⟨(a.val + b.val) % 7, Nat.mod_lt _ (by omega)⟩
  neg := fun a => ⟨(7 - a.val) % 7, Nat.mod_lt _ (by omega)⟩
  mul := fun a b => ⟨(a.val * b.val) % 7, Nat.mod_lt _ (by omega)⟩
  inv := f7Inv
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  mul_add := by decide
  mul_inv_cancel := by decide
  one_ne_zero := by decide
  char_seven := by decide

end OMA.S_mo_244082

theorem OMA.solution : type_of% @OMA.S_mo_244082.main :=
  ⟨OMA.S_mo_244082.part1_degree_multiplicity,
   fun K =>
     ⟨OMA.S_mo_244082.part2a_smooth_at_infty K,
      OMA.S_mo_244082.part2a_gluing K,
      OMA.S_mo_244082.part2b_nontrivial K,
      OMA.S_mo_244082.part2c_singular_locus K⟩,
   ⟨OMA.S_mo_244082.F7⟩⟩
