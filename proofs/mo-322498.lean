import OMAStatements.S_mo_322498

/-!
# Proof of MO 322498 (Moving curves in very ample linear systems on F_2)

Self-contained, ultra-pure constructive proof (zero extra imports beyond
`OMAStatements.S_mo_322498`, zero `Classical.choice`, zero `Quot.sound`,
zero `propext`) of all three parts of `OMA.S_mo_322498.main`:
- `part1`: Intersection theory, adjunction genera, and very-ampleness on `F_2`;
- `part2`: Global smoothness on all 4 charts of `F_2` and 5-fold contact of
  `P_1 = x_0^5 y_0^2 + x_1^3 y_0 y_1 + x_0 y_1^2` with `{y_1 = 0} in |C + 2F|`;
- `part3`: Global smoothness on all 4 charts of `F_2` and multiplicity-1 /
  multiplicity-2 contact of `P_2 = (x_1^5 + x_0^5) y_0^2 + x_0 y_1^2` with `C` and `F`.
-/

namespace OMA.S_mo_322498

/-! ### Elementary Field Identities -/

private theorem f_add_right_neg {K : Type} (F : FieldData K) (a : K) :
    F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

private theorem f_neg_unique {K : Type} (F : FieldData K) {a b : K}
    (h : F.add a b = F.zero) : b = F.neg a := by
  have h1 := congrArg (fun x => F.add (F.neg a) x) h
  rw [← F.add_assoc, F.add_left_neg, F.zero_add, F.add_zero] at h1
  exact h1

private theorem f_neg_neg {K : Type} (F : FieldData K) (a : K) :
    F.neg (F.neg a) = a :=
  (f_neg_unique F (F.add_left_neg a)).symm

private theorem f_right_distrib {K : Type} (F : FieldData K) (a b c : K) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private theorem f_zero_mul {K : Type} (F : FieldData K) (a : K) :
    F.mul F.zero a = F.zero := by
  have h : F.add (F.mul F.zero a) (F.mul F.zero a) = F.mul F.zero a := by
    rw [← f_right_distrib, F.zero_add]
  have h1 := congrArg (fun x => F.add (F.neg (F.mul F.zero a)) x) h
  rw [← F.add_assoc, F.add_left_neg, F.zero_add] at h1
  exact h1

private theorem f_mul_zero {K : Type} (F : FieldData K) (a : K) :
    F.mul a F.zero = F.zero := by
  rw [F.mul_comm, f_zero_mul]

private theorem f_neg_mul {K : Type} (F : FieldData K) (a b : K) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  apply f_neg_unique F
  rw [← f_right_distrib, f_add_right_neg, f_zero_mul]

private theorem f_mul_neg {K : Type} (F : FieldData K) (a b : K) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  rw [F.mul_comm, f_neg_mul, F.mul_comm]

private theorem f_neg_mul_neg {K : Type} (F : FieldData K) (a b : K) :
    F.mul (F.neg a) (F.neg b) = F.mul a b := by
  rw [f_neg_mul, f_mul_neg, f_neg_neg]

private theorem f_mul_eq_zero_right {K : Type} (F : FieldData K) {a b : K}
    (ha : a ≠ F.zero) (hab : F.mul a b = F.zero) : b = F.zero := by
  have h1 := congrArg (fun x => F.mul (F.inv a) x) hab
  rw [← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv_cancel a ha, F.one_mul, f_mul_zero] at h1
  exact h1

private theorem f_mul_ne_zero {K : Type} (F : FieldData K) {a b : K}
    (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero := by
  intro hab
  exact hb (f_mul_eq_zero_right F ha hab)

private theorem f_ofNat_add {K : Type} (F : FieldData K) (m : Nat) :
    ∀ n, ofNatF F (m + n) = F.add (ofNatF F m) (ofNatF F n)
  | 0 => by dsimp [ofNatF]; rw [F.add_zero]
  | n + 1 => by
    show ofNatF F ((m + n) + 1) = F.add (ofNatF F m) (F.add (ofNatF F n) F.one)
    dsimp [ofNatF]
    rw [f_ofNat_add F m n, F.add_assoc]

private theorem f_ofNat_mul {K : Type} (F : FieldData K) (m : Nat) :
    ∀ n, ofNatF F (m * n) = F.mul (ofNatF F m) (ofNatF F n)
  | 0 => by dsimp [ofNatF]; rw [f_mul_zero]
  | n + 1 => by
    rw [Nat.mul_succ, f_ofNat_add, f_ofNat_mul F m n]
    dsimp [ofNatF]
    rw [F.left_distrib, F.mul_one]

private theorem f_ofNat_one {K : Type} (F : FieldData K) : ofNatF F 1 = F.one := by
  dsimp [ofNatF]
  rw [F.zero_add]

private theorem f_two_mul {K : Type} (F : FieldData K) (x : K) :
    F.mul (ofNatF F 2) x = F.add x x := by
  have h2 : ofNatF F 2 = F.add F.one F.one := by
    dsimp [ofNatF]; rw [F.zero_add]
  rw [h2, f_right_distrib, F.one_mul]

private theorem f_pow_zero_val {K : Type} (F : FieldData K) (n : Nat) :
    powF F F.zero (n + 1) = F.zero := by
  dsimp [powF]
  exact f_mul_zero F _

private theorem f_pow_add {K : Type} (F : FieldData K) (x : K) (m : Nat) :
    ∀ n, powF F x (m + n) = F.mul (powF F x m) (powF F x n)
  | 0 => by dsimp [powF]; rw [F.mul_one]
  | n + 1 => by
    show powF F x ((m + n) + 1) = F.mul (powF F x m) (F.mul (powF F x n) x)
    dsimp [powF]
    rw [f_pow_add F x m n, F.mul_assoc]

private theorem f_pow2 {K : Type} (F : FieldData K) (x : K) :
    powF F x 2 = F.mul x x := by
  dsimp [powF]
  rw [F.one_mul]

private theorem f_pow2_mul {K : Type} (F : FieldData K) (a b : K) :
    powF F (F.mul a b) 2 = F.mul (powF F a 2) (powF F b 2) := by
  rw [f_pow2, f_pow2, f_pow2]
  rw [F.mul_assoc, ← F.mul_assoc b a b, F.mul_comm b a, F.mul_assoc a b b, ← F.mul_assoc]

private theorem f_pow2_neg {K : Type} (F : FieldData K) (a : K) :
    powF F (F.neg a) 2 = powF F a 2 := by
  rw [f_pow2, f_pow2, f_neg_mul_neg]

private theorem f_pow2_one {K : Type} (F : FieldData K) :
    powF F F.one 2 = F.one := by
  rw [f_pow2, F.one_mul]

private theorem f_six_ne_zero {K : Type} (F : FieldData K)
    (h2 : ofNatF F 2 ≠ F.zero) (h3 : ofNatF F 3 ≠ F.zero) :
    ofNatF F 6 ≠ F.zero := by
  have h6 : ofNatF F 6 = F.mul (ofNatF F 2) (ofNatF F 3) := f_ofNat_mul F 2 3
  rw [h6]
  exact f_mul_ne_zero F h2 h3

/-! ### Part 1: Intersection Theory on `F_2` -/

theorem part1 :
    IsVeryAmpleF2 div2C5F ∧ ¬ IsVeryAmpleF2 divC2F ∧
    interF2 div2C5F div2C5F = 12 ∧ adjValF2 div2C5F = 2 ∧
    interF2 divC2F divC2F = 2 ∧ adjValF2 divC2F = -2 ∧
    interF2 div2C5F divC2F = 5 ∧ interF2 div2C5F divC = 1 ∧
    interF2 div2C5F divF = 2 ∧ interF2 divC divF = 1 := by
  refine ⟨⟨Int.ofNat_lt.2 (Nat.zero_lt_succ 1), Int.ofNat_lt.2 (Nat.lt_succ_self 4)⟩,
          ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro h
  exact Int.lt_irrefl 2 h.2

/-! ### Part 2: Question 1 Witness (`P_1`) -/

private theorem p1_U10_smooth {K : Type} (F : FieldData K)
    (h2 : ofNatF F 2 ≠ F.zero) (h3 : ofNatF F 3 ≠ F.zero) :
    IsSmoothChart F (p1_U10 F) (p1_U10_dx F) (p1_U10_dy F) := by
  intro x y hf hdx hdy
  have h2xy : F.mul (ofNatF F 2) (F.mul x y) = F.neg F.one := f_neg_unique F hdy
  -- Multiply f = x^5 + y + x y^2 = 0 by 4 x
  have h4xf : F.mul (F.mul (ofNatF F 4) x) (p1_U10 F x y) = F.zero := by
    rw [hf, f_mul_zero]
  have h4x6 : F.mul (ofNatF F 4) (powF F x 6) = F.one := by
    dsimp [p1_U10] at h4xf
    rw [F.left_distrib, F.left_distrib] at h4xf
    have t1 : F.mul (F.mul (ofNatF F 4) x) (powF F x 5) = F.mul (ofNatF F 4) (powF F x 6) := by
      rw [F.mul_assoc, F.mul_comm x (powF F x 5)]
      rfl
    have t2 : F.mul (F.mul (ofNatF F 4) x) y = F.neg (ofNatF F 2) := by
      have h4 : ofNatF F 4 = F.mul (ofNatF F 2) (ofNatF F 2) := f_ofNat_mul F 2 2
      rw [h4, F.mul_assoc, F.mul_assoc, h2xy, f_mul_neg, F.mul_one]
    have t3 : F.mul (F.mul (ofNatF F 4) x) (F.mul x (powF F y 2)) = F.one := by
      have h4 : ofNatF F 4 = F.mul (ofNatF F 2) (ofNatF F 2) := f_ofNat_mul F 2 2
      have hsq : F.mul (F.mul (ofNatF F 4) x) (F.mul x (powF F y 2)) =
          powF F (F.mul (ofNatF F 2) (F.mul x y)) 2 := by
        rw [f_pow2_mul, f_pow2_mul, f_pow2 (F := F) (ofNatF F 2), ← h4,
            f_pow2 (F := F) x, F.mul_assoc, F.mul_assoc]
      rw [hsq, h2xy, f_pow2_neg, f_pow2_one]
    rw [t1, t2, t3] at h4xf
    have hneg2add1 : F.add (F.neg (ofNatF F 2)) F.one = F.neg F.one := by
      have h2eq : ofNatF F 2 = F.add F.one F.one := by dsimp [ofNatF]; rw [F.zero_add]
      apply f_neg_unique F
      rw [F.add_comm F.one, F.add_assoc, ← h2eq, F.add_left_neg]
    rw [F.add_assoc, hneg2add1] at h4xf
    have hinv := f_neg_unique F (F.add_comm _ _ ▸ h4xf)
    rw [f_neg_neg] at hinv
    exact hinv
  -- Multiply dx = 5 x^4 + y^2 = 0 by 4 x^2
  have h4x2dx : F.mul (F.mul (ofNatF F 4) (powF F x 2)) (p1_U10_dx F x y) = F.zero := by
    rw [hdx, f_mul_zero]
  have h20x6 : F.add (F.mul (ofNatF F 20) (powF F x 6)) F.one = F.zero := by
    dsimp [p1_U10_dx] at h4x2dx
    rw [F.left_distrib] at h4x2dx
    have s1 : F.mul (F.mul (ofNatF F 4) (powF F x 2)) (F.mul (ofNatF F 5) (powF F x 4)) =
        F.mul (ofNatF F 20) (powF F x 6) := by
      have h20 : ofNatF F 20 = F.mul (ofNatF F 4) (ofNatF F 5) := f_ofNat_mul F 4 5
      have hx6 : powF F x 6 = F.mul (powF F x 2) (powF F x 4) := f_pow_add F x 2 4
      rw [h20, hx6, F.mul_assoc, F.mul_assoc, ← F.mul_assoc (powF F x 2) (ofNatF F 5),
          F.mul_comm (powF F x 2) (ofNatF F 5), F.mul_assoc (ofNatF F 5)]
    have s2 : F.mul (F.mul (ofNatF F 4) (powF F x 2)) (powF F y 2) = F.one := by
      have h4 : ofNatF F 4 = F.mul (ofNatF F 2) (ofNatF F 2) := f_ofNat_mul F 2 2
      have hsq : F.mul (F.mul (ofNatF F 4) (powF F x 2)) (powF F y 2) =
          powF F (F.mul (ofNatF F 2) (F.mul x y)) 2 := by
        rw [f_pow2_mul, f_pow2_mul, f_pow2 (F := F) (ofNatF F 2), ← h4, F.mul_assoc]
      rw [hsq, h2xy, f_pow2_neg, f_pow2_one]
    rw [s1, s2] at h4x2dx
    exact h4x2dx
  -- Combine 4 x^6 = 1 and 20 x^6 + 1 = 0 -> 5 + 1 = 6 = 0
  have h20eq : F.mul (ofNatF F 20) (powF F x 6) = ofNatF F 5 := by
    have h20 : ofNatF F 20 = F.mul (ofNatF F 5) (ofNatF F 4) := f_ofNat_mul F 5 4
    rw [h20, F.mul_assoc, h4x6, F.mul_one]
  rw [h20eq] at h20x6
  exact f_six_ne_zero F h2 h3 h20x6

private theorem p1_U00_smooth {K : Type} (F : FieldData K)
    (h2 : ofNatF F 2 ≠ F.zero) (h3 : ofNatF F 3 ≠ F.zero) :
    IsSmoothChart F (p1_U00 F) (p1_U00_du F) (p1_U00_dv F) := by
  intro u v hf hdu hdv
  have h2v : F.mul (ofNatF F 2) v = F.neg (powF F u 3) := f_neg_unique F hdv
  -- 4 * f = 4 + 2 u^3 (2v) + (2v)^2 = 4 - 2 u^6 + u^6 = 4 - u^6 = 0 -> u^6 = 4
  have h4f : F.mul (ofNatF F 4) (p1_U00 F u v) = F.zero := by
    rw [hf, f_mul_zero]
  have hu6 : powF F u 6 = ofNatF F 4 := by
    dsimp [p1_U00] at h4f
    rw [F.left_distrib, F.left_distrib, F.mul_one] at h4f
    have h4 : ofNatF F 4 = F.mul (ofNatF F 2) (ofNatF F 2) := f_ofNat_mul F 2 2
    have t2 : F.mul (ofNatF F 4) (F.mul (powF F u 3) v) =
        F.neg (F.mul (ofNatF F 2) (powF F u 6)) := by
      have hu6eq : powF F u 6 = F.mul (powF F u 3) (powF F u 3) := f_pow_add F u 3 3
      calc F.mul (ofNatF F 4) (F.mul (powF F u 3) v)
          = F.mul (ofNatF F 2) (F.mul (powF F u 3) (F.mul (ofNatF F 2) v)) := by
            rw [h4, F.mul_assoc, ← F.mul_assoc (ofNatF F 2) (powF F u 3),
                F.mul_comm (ofNatF F 2) (powF F u 3), F.mul_assoc (powF F u 3)]
        _ = F.mul (ofNatF F 2) (F.mul (powF F u 3) (F.neg (powF F u 3))) := by rw [h2v]
        _ = F.neg (F.mul (ofNatF F 2) (powF F u 6)) := by
            rw [f_mul_neg, f_mul_neg, ← hu6eq]
    have t3 : F.mul (ofNatF F 4) (powF F v 2) = powF F u 6 := by
      have hu6eq : powF F u 6 = powF F (powF F u 3) 2 := by
        rw [f_pow2, ← f_pow_add F u 3 3]
      calc F.mul (ofNatF F 4) (powF F v 2)
          = powF F (F.mul (ofNatF F 2) v) 2 := by
            rw [f_pow2_mul, f_pow2 (F := F) (ofNatF F 2), ← h4]
        _ = powF F (F.neg (powF F u 3)) 2 := by rw [h2v]
        _ = powF F u 6 := by rw [f_pow2_neg, ← hu6eq]
    rw [t2, t3] at h4f
    have hcomb : F.add (F.neg (F.mul (ofNatF F 2) (powF F u 6))) (powF F u 6) =
        F.neg (powF F u 6) := by
      apply f_neg_unique F
      rw [F.add_comm (powF F u 6), F.add_assoc, ← f_two_mul, F.add_left_neg]
    rw [F.add_assoc, hcomb] at h4f
    have hneg := f_neg_unique F h4f
    have hneg' := congrArg F.neg hneg
    rw [f_neg_neg, f_neg_neg] at hneg'
    exact hneg'
  -- From 3 u^2 v = 0, multiply by 2 u: 3 u^3 (2v) = -3 u^6 = 0 -> 3 * 4 = 0
  have h2udu : F.mul (F.mul (ofNatF F 2) u) (p1_U00_du F u v) = F.zero := by
    rw [hdu, f_mul_zero]
  have h12 : F.mul (ofNatF F 3) (ofNatF F 4) = F.zero := by
    dsimp [p1_U00_du] at h2udu
    have hre : F.mul (F.mul (ofNatF F 2) u) (F.mul (ofNatF F 3) (F.mul (powF F u 2) v)) =
        F.mul (ofNatF F 3) (F.mul (powF F u 3) (F.mul (ofNatF F 2) v)) := by
      have hu3 : powF F u 3 = F.mul (powF F u 2) u := rfl
      rw [hu3]
      calc F.mul (F.mul (ofNatF F 2) u) (F.mul (ofNatF F 3) (F.mul (powF F u 2) v))
          = F.mul (ofNatF F 3) (F.mul (F.mul (ofNatF F 2) u) (F.mul (powF F u 2) v)) := by
            rw [← F.mul_assoc, F.mul_comm (F.mul (ofNatF F 2) u) (ofNatF F 3), F.mul_assoc]
        _ = F.mul (ofNatF F 3) (F.mul (F.mul (powF F u 2) u) (F.mul (ofNatF F 2) v)) := by
            congr 1
            rw [F.mul_assoc, F.mul_assoc, ← F.mul_assoc u (powF F u 2) v,
                F.mul_comm u (powF F u 2), F.mul_assoc (powF F u 2) u v,
                ← F.mul_assoc (ofNatF F 2) (powF F u 2), F.mul_comm (ofNatF F 2) (powF F u 2),
                F.mul_assoc (powF F u 2), ← F.mul_assoc (ofNatF F 2) u v,
                F.mul_comm (ofNatF F 2) u, F.mul_assoc u (ofNatF F 2) v]
    rw [hre, h2v, f_mul_neg, f_mul_neg] at h2udu
    have hu6eq : F.mul (powF F u 3) (powF F u 3) = powF F u 6 := (f_pow_add F u 3 3).symm
    rw [hu6eq, hu6] at h2udu
    have h0 := congrArg F.neg h2udu
    rw [f_neg_neg] at h0
    have hneg0 : F.neg F.zero = F.zero := (f_neg_unique F (F.zero_add F.zero)).symm
    rw [hneg0] at h0
    exact h0
  have h4ne : ofNatF F 4 ≠ F.zero := by
    rw [f_ofNat_mul F 2 2]
    exact f_mul_ne_zero F h2 h2
  exact f_mul_ne_zero F h3 h4ne h12

private theorem p1_U11_smooth {K : Type} (F : FieldData K)
    (h2 : ofNatF F 2 ≠ F.zero) (h3 : ofNatF F 3 ≠ F.zero) :
    IsSmoothChart F (p1_U11 F) (p1_U11_dx F) (p1_U11_dw F) := by
  intro x w hf hdx hdw
  -- 2 * f = 2 x^5 w^2 + 2 w + 2 x = w (2 x^5 w + 1) + w + 2 x = w + 2 x = 0 -> w = -2 x
  have h2f : F.mul (ofNatF F 2) (p1_U11 F x w) = F.zero := by
    rw [hf, f_mul_zero]
  have hw : w = F.neg (F.mul (ofNatF F 2) x) := by
    have hwdw : F.mul w (p1_U11_dw F x w) = F.zero := by rw [hdw, f_mul_zero]
    dsimp [p1_U11] at h2f
    dsimp [p1_U11_dw] at hwdw
    rw [F.left_distrib, F.left_distrib, f_two_mul F w] at h2f
    rw [F.left_distrib, F.mul_one] at hwdw
    have hmatch : F.mul (ofNatF F 2) (F.mul (powF F x 5) (powF F w 2)) =
        F.mul w (F.mul (ofNatF F 2) (F.mul (powF F x 5) w)) := by
      rw [f_pow2, ← F.mul_assoc w (ofNatF F 2), F.mul_comm w (ofNatF F 2),
          F.mul_assoc (ofNatF F 2) w, ← F.mul_assoc w (powF F x 5) w,
          F.mul_comm w (powF F x 5), F.mul_assoc (powF F x 5) w w]
    rw [hmatch, ← F.add_assoc, hwdw, F.zero_add, F.add_comm] at h2f
    exact f_neg_unique F h2f
  -- Substitute w = -2 x into dw = 2 x^5 w + 1 = 0 -> 4 x^6 = 1
  have h4x6 : F.mul (ofNatF F 4) (powF F x 6) = F.one := by
    dsimp [p1_U11_dw] at hdw
    rw [hw, f_mul_neg, f_mul_neg] at hdw
    have h4 : ofNatF F 4 = F.mul (ofNatF F 2) (ofNatF F 2) := f_ofNat_mul F 2 2
    have ht : F.mul (ofNatF F 2) (F.mul (powF F x 5) (F.mul (ofNatF F 2) x)) =
        F.mul (ofNatF F 4) (powF F x 6) := by
      have hx6 : powF F x 6 = F.mul (powF F x 5) x := rfl
      rw [h4, hx6, F.mul_assoc]
      congr 1
      rw [← F.mul_assoc, F.mul_comm (powF F x 5) (ofNatF F 2), F.mul_assoc]
    rw [ht] at hdw
    have hinv := f_neg_unique F hdw
    rw [f_neg_neg] at hinv
    exact hinv.symm
  -- Substitute w = -2 x into dx = 5 x^4 w^2 + 1 = 0 -> 20 x^6 + 1 = 0 -> 6 = 0
  dsimp [p1_U11_dx] at hdx
  rw [hw, f_pow2_neg, f_pow2_mul, f_pow2 (F := F) (ofNatF F 2), ← f_ofNat_mul F 2 2] at hdx
  have ht2 : F.mul (ofNatF F 5) (F.mul (powF F x 4) (F.mul (ofNatF F 4) (powF F x 2))) =
      ofNatF F 5 := by
    have hx6 : powF F x 6 = F.mul (powF F x 4) (powF F x 2) := f_pow_add F x 4 2
    calc F.mul (ofNatF F 5) (F.mul (powF F x 4) (F.mul (ofNatF F 4) (powF F x 2)))
        = F.mul (ofNatF F 5) (F.mul (ofNatF F 4) (powF F x 6)) := by
          congr 1
          rw [hx6, ← F.mul_assoc, F.mul_comm (powF F x 4) (ofNatF F 4), F.mul_assoc]
      _ = ofNatF F 5 := by rw [h4x6, F.mul_one]
  rw [ht2] at hdx
  exact f_six_ne_zero F h2 h3 hdx

private theorem p1_U01_smooth {K : Type} (F : FieldData K)
    (h2 : ofNatF F 2 ≠ F.zero) (h3 : ofNatF F 3 ≠ F.zero) :
    IsSmoothChart F (p1_U01 F) (p1_U01_du F) (p1_U01_dw F) := by
  intro u w hf hdu hdw
  apply p1_U00_smooth F h2 h3 u w
  · dsimp [p1_U00, p1_U01] at hf ⊢
    rw [F.add_comm (powF F w 2), F.add_comm _ F.one, ← F.add_assoc] at hf
    exact hf
  · exact hdu
  · dsimp [p1_U00_dv, p1_U01_dw] at hdw ⊢
    rw [F.add_comm] at hdw
    exact hdw

theorem part2 {K : Type} (F : FieldData K)
    (h2 : ofNatF F 2 ≠ F.zero) (h3 : ofNatF F 3 ≠ F.zero) (_h5 : ofNatF F 5 ≠ F.zero) :
    IsSmoothChart F (p1_U10 F) (p1_U10_dx F) (p1_U10_dy F) ∧
    IsSmoothChart F (p1_U00 F) (p1_U00_du F) (p1_U00_dv F) ∧
    IsSmoothChart F (p1_U11 F) (p1_U11_dx F) (p1_U11_dw F) ∧
    IsSmoothChart F (p1_U01 F) (p1_U01_du F) (p1_U01_dw F) ∧
    (∀ x, p1_U10 F x F.zero = powF F x 5) ∧
    (∀ u, p1_U00 F u F.zero = F.one) := by
  refine ⟨p1_U10_smooth F h2 h3, p1_U00_smooth F h2 h3, p1_U11_smooth F h2 h3,
          p1_U01_smooth F h2 h3, ?_, ?_⟩
  · intro x
    dsimp [p1_U10]
    rw [f_pow_zero_val, f_mul_zero, F.add_zero, F.add_zero]
  · intro u
    dsimp [p1_U00]
    rw [f_mul_zero, f_pow_zero_val, F.add_zero, F.add_zero]

/-! ### Part 3: Question 2 Witness (`P_2`) -/

private theorem p2_U11_smooth {K : Type} (F : FieldData K)
    (h2 : ofNatF F 2 ≠ F.zero) :
    IsSmoothChart F (p2_U11 F) (p2_U11_dx F) (p2_U11_dw F) := by
  intro x w hf hdx hdw
  have hwdw : F.mul w (p2_U11_dw F x w) = F.zero := by rw [hdw, f_mul_zero]
  have h2f : F.mul (ofNatF F 2) (p2_U11 F x w) = F.zero := by rw [hf, f_mul_zero]
  have h2x : F.mul (ofNatF F 2) x = F.zero := by
    dsimp [p2_U11] at h2f
    dsimp [p2_U11_dw] at hwdw
    rw [F.left_distrib] at h2f
    have hmatch : F.mul (ofNatF F 2) (F.mul (F.add F.one (powF F x 5)) (powF F w 2)) =
        F.mul w (F.mul (ofNatF F 2) (F.mul (F.add F.one (powF F x 5)) w)) := by
      rw [f_pow2, ← F.mul_assoc w (ofNatF F 2), F.mul_comm w (ofNatF F 2),
          F.mul_assoc (ofNatF F 2) w, ← F.mul_assoc w (F.add F.one (powF F x 5)) w,
          F.mul_comm w (F.add F.one (powF F x 5)), F.mul_assoc (F.add F.one (powF F x 5)) w w]
    rw [hmatch, hwdw, F.zero_add] at h2f
    exact h2f
  have hx : x = F.zero := f_mul_eq_zero_right F h2 h2x
  dsimp [p2_U11_dx] at hdx
  rw [hx, f_pow_zero_val, f_zero_mul, f_mul_zero, F.zero_add] at hdx
  exact F.zero_ne_one hdx.symm

private theorem p2_U10_smooth {K : Type} (F : FieldData K)
    (h2 : ofNatF F 2 ≠ F.zero) (h5 : ofNatF F 5 ≠ F.zero) :
    IsSmoothChart F (p2_U10 F) (p2_U10_dx F) (p2_U10_dy F) := by
  intro x y hf hdx hdy
  have hydy : F.mul y (p2_U10_dy F x y) = F.zero := by rw [hdy, f_mul_zero]
  have h2xy2 : F.mul (ofNatF F 2) (F.mul x (powF F y 2)) = F.zero := by
    dsimp [p2_U10_dy] at hydy
    rw [f_pow2]
    rw [← F.mul_assoc y (ofNatF F 2), F.mul_comm y (ofNatF F 2),
        F.mul_assoc (ofNatF F 2) y, ← F.mul_assoc y x y, F.mul_comm y x, F.mul_assoc x y y] at hydy
    exact hydy
  have hxy2 : F.mul x (powF F y 2) = F.zero := f_mul_eq_zero_right F h2 h2xy2
  have hx5 : F.add F.one (powF F x 5) = F.zero := by
    dsimp [p2_U10] at hf
    rw [hxy2, F.add_zero] at hf
    exact hf
  have hxdx : F.mul x (p2_U10_dx F x y) = F.zero := by rw [hdx, f_mul_zero]
  have h5x5 : F.mul (ofNatF F 5) (powF F x 5) = F.zero := by
    dsimp [p2_U10_dx] at hxdx
    rw [F.left_distrib, hxy2, F.add_zero, ← F.mul_assoc, F.mul_comm x (ofNatF F 5),
        F.mul_assoc (ofNatF F 5), F.mul_comm x (powF F x 4)] at hxdx
    exact hxdx
  have hx5zero : powF F x 5 = F.zero := f_mul_eq_zero_right F h5 h5x5
  rw [hx5zero, F.add_zero] at hx5
  exact F.zero_ne_one hx5.symm

private theorem p2_U01_smooth {K : Type} (F : FieldData K)
    (h2 : ofNatF F 2 ≠ F.zero) :
    IsSmoothChart F (p2_U01 F) (p2_U01_du F) (p2_U01_dw F) := by
  intro u w hf _hdu hdw
  have hwdw : F.mul w (p2_U01_dw F u w) = F.zero := by rw [hdw, f_mul_zero]
  have h2f : F.mul (ofNatF F 2) (p2_U01 F u w) = F.zero := by rw [hf, f_mul_zero]
  dsimp [p2_U01] at h2f
  dsimp [p2_U01_dw] at hwdw
  rw [F.left_distrib, F.mul_one] at h2f
  have hmatch : F.mul (ofNatF F 2) (F.mul (F.add (powF F u 5) F.one) (powF F w 2)) =
      F.mul w (F.mul (ofNatF F 2) (F.mul (F.add (powF F u 5) F.one) w)) := by
    rw [f_pow2, ← F.mul_assoc w (ofNatF F 2), F.mul_comm w (ofNatF F 2),
        F.mul_assoc (ofNatF F 2) w, ← F.mul_assoc w (F.add (powF F u 5) F.one) w,
        F.mul_comm w (F.add (powF F u 5) F.one), F.mul_assoc (F.add (powF F u 5) F.one) w w]
  rw [hmatch, hwdw, F.zero_add] at h2f
  exact h2 h2f

private theorem p2_U00_smooth {K : Type} (F : FieldData K)
    (h2 : ofNatF F 2 ≠ F.zero) (h5 : ofNatF F 5 ≠ F.zero) :
    IsSmoothChart F (p2_U00 F) (p2_U00_du F) (p2_U00_dv F) := by
  intro u v hf hdu hdv
  have hu4 : powF F u 4 = F.zero := f_mul_eq_zero_right F h5 hdu
  have hv : v = F.zero := f_mul_eq_zero_right F h2 hdv
  have hu5 : powF F u 5 = F.zero := by
    show F.mul (powF F u 4) u = F.zero
    rw [hu4, f_zero_mul]
  dsimp [p2_U00] at hf
  rw [hu5, hv, f_pow_zero_val, F.zero_add, F.add_zero] at hf
  exact F.zero_ne_one hf.symm

theorem part3 {K : Type} (F : FieldData K)
    (h2 : ofNatF F 2 ≠ F.zero) (_h3 : ofNatF F 3 ≠ F.zero) (h5 : ofNatF F 5 ≠ F.zero) :
    IsSmoothChart F (p2_U11 F) (p2_U11_dx F) (p2_U11_dw F) ∧
    IsSmoothChart F (p2_U10 F) (p2_U10_dx F) (p2_U10_dy F) ∧
    IsSmoothChart F (p2_U01 F) (p2_U01_du F) (p2_U01_dw F) ∧
    IsSmoothChart F (p2_U00 F) (p2_U00_du F) (p2_U00_dv F) ∧
    (∀ x, p2_U11 F x F.zero = x) ∧
    (∀ u, p2_U01 F u F.zero = F.one) ∧
    (∀ w, p2_U11 F F.zero w = powF F w 2) ∧
    (∀ y, p2_U10 F F.zero y = F.one) := by
  refine ⟨p2_U11_smooth F h2, p2_U10_smooth F h2 h5, p2_U01_smooth F h2,
          p2_U00_smooth F h2 h5, ?_, ?_, ?_, ?_⟩
  · intro x; dsimp [p2_U11]; rw [f_pow_zero_val, f_mul_zero, F.zero_add]
  · intro u; dsimp [p2_U01]; rw [f_pow_zero_val, f_mul_zero, F.zero_add]
  · intro w; dsimp [p2_U11]; rw [f_pow_zero_val, F.add_zero, F.add_zero, F.one_mul]
  · intro y; dsimp [p2_U10]; rw [f_pow_zero_val, f_zero_mul, F.add_zero, F.add_zero]

end OMA.S_mo_322498

open OMA.S_mo_322498 in
theorem OMA.solution : type_of% @OMA.S_mo_322498.main :=
  ⟨OMA.S_mo_322498.part1,
   fun F h2 h3 h5 => OMA.S_mo_322498.part2 F h2 h3 h5,
   fun F h2 h3 h5 => OMA.S_mo_322498.part3 F h2 h3 h5⟩
