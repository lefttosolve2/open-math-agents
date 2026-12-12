import OMAStatements.S_mo_295336

open OMA.S_mo_295336

namespace Mo295336Proof

/-! ### Part 0: Self-contained CommRing and Field helpers -/

private theorem two_eq {R : Type} [CommRing R] : (2 : R) = 1 + 1 := by
  have h0 : ((0 : Nat) : R) = 0 := AddMonoidWithOne.natCast_zero
  have h1 : ((1 : Nat) : R) = 1 := by
    calc
      ((1 : Nat) : R) = ((0 : Nat) : R) + 1 := AddMonoidWithOne.natCast_succ 0
      _ = 1 := by rw [h0, zero_add]
  calc
    (2 : R) = ((1 : Nat) : R) + 1 := AddMonoidWithOne.natCast_succ 1
    _ = 1 + 1 := by rw [h1]

private theorem add_neg_cancel_r {R : Type} [CommRing R] (a : R) : a + -a = 0 := by
  rw [add_comm, neg_add_cancel]

private theorem add_right_cancel_r {R : Type} [CommRing R] {a b c : R} (h : a + c = b + c) :
    a = b := by
  have h1 : (a + c) + -c = (b + c) + -c := congrArg (· + -c) h
  rw [add_assoc, add_assoc, add_neg_cancel_r, add_zero, add_zero] at h1
  exact h1

private theorem eq_neg_of_add_eq_zero_r {R : Type} [CommRing R] {a b : R} (h : a + b = 0) :
    a = -b := by
  apply add_right_cancel_r (c := b)
  rw [h, neg_add_cancel]

private theorem neg_neg_r {R : Type} [CommRing R] (a : R) : -(-a) = a := by
  symm
  exact eq_neg_of_add_eq_zero_r (add_neg_cancel_r a)

private theorem neg_zero_r {R : Type} [CommRing R] : -(0 : R) = 0 := by
  symm
  exact eq_neg_of_add_eq_zero_r (add_zero 0)

private theorem neg_add_r {R : Type} [CommRing R] (a b : R) : -(a + b) = -a + -b := by
  symm
  apply eq_neg_of_add_eq_zero_r
  calc
    (-a + -b) + (a + b) = (-a + a) + (-b + b) := by
      rw [add_assoc, ← add_assoc (-b) a b, add_comm (-b) a, add_assoc a (-b) b, ← add_assoc]
    _ = 0 + 0 := by rw [neg_add_cancel, neg_add_cancel]
    _ = 0 := add_zero 0

private theorem neg_mul_r {R : Type} [CommRing R] (a b : R) : (-a) * b = -(a * b) := by
  apply eq_neg_of_add_eq_zero_r
  rw [← right_distrib, neg_add_cancel, zero_mul]

private theorem mul_neg_r {R : Type} [CommRing R] (a b : R) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul_r, mul_comm]

private theorem neg_mul_neg_r {R : Type} [CommRing R] (a b : R) : (-a) * (-b) = a * b := by
  rw [neg_mul_r, mul_neg_r, neg_neg_r]

private theorem sub_self_r {R : Type} [CommRing R] (a : R) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel_r]

private theorem sub_zero_r {R : Type} [CommRing R] (a : R) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero_r, add_zero]

private theorem sub_sub_comm_r {R : Type} [CommRing R] (a b c : R) :
    a - b - c = a - c - b := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
      add_assoc, add_comm (-b) (-c), ← add_assoc]

private theorem eq_of_sub_eq_zero_r {R : Type} [CommRing R] {a b : R} (h : a - b = 0) : a = b := by
  have h1 : (a - b) + b = 0 + b := congrArg (· + b) h
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at h1
  exact h1

private theorem sub_mul_r {R : Type} [CommRing R] (a b c : R) :
    (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul_r, ← sub_eq_add_neg]

private theorem two_mul_r {R : Type} [CommRing R] (a : R) : (2 : R) * a = a + a := by
  rw [two_eq, right_distrib, one_mul]

private theorem mul_four_reassoc {R : Type} [CommRing R] (a b c d : R) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [mul_assoc, ← mul_assoc b c d, mul_comm b c, mul_assoc c b d, ← mul_assoc]

private theorem sq_add_sub_sq_sub {R : Type} [CommRing R] (a b : R) :
    (a + b) * (a + b) - (a - b) * (a - b) = (2 * a) * (2 * b) := by
  have h1 : (a + b) * (a + b) = (a * a + b * b) + 2 * (a * b) := by
    rw [right_distrib, left_distrib, left_distrib, mul_comm b a, two_mul_r]
    rw [add_assoc, ← add_assoc (a * b) (a * b) (b * b),
        add_comm (a * b + a * b) (b * b), ← add_assoc]
  have h2 : (a - b) * (a - b) = (a * a + b * b) + -(2 * (a * b)) := by
    rw [sub_eq_add_neg, right_distrib, left_distrib, left_distrib,
        mul_neg_r, neg_mul_r, neg_mul_neg_r, mul_comm b a, two_mul_r, neg_add_r]
    rw [add_assoc, ← add_assoc (-(a * b)) (-(a * b)) (b * b),
        add_comm (-(a * b) + -(a * b)) (b * b), ← add_assoc]
  have h3 : (2 * a) * (2 * b) = 2 * (a * b) + 2 * (a * b) := by
    rw [two_mul_r a, two_mul_r b, right_distrib, left_distrib, two_mul_r]
  rw [h1, h2, h3, sub_eq_add_neg, neg_add_r, neg_neg_r]
  rw [add_assoc, ← add_assoc (2 * (a * b)) (-(a * a + b * b)) (2 * (a * b)),
      add_comm (2 * (a * b)) (-(a * a + b * b)),
      ← add_assoc (a * a + b * b), ← add_assoc (a * a + b * b),
      add_neg_cancel_r, zero_add]

/-! ### Part 1: Algebraic parametrization identities over any CommRing -/

private theorem pell_param_id {R : Type} [CommRing R] (u v : R) :
    let p := pellParam u v
    pellHom p.1 p.2.1 p.2.2 = 0 := by
  dsimp [pellParam, pellHom]
  have hsq := sq_add_sub_sq_sub (u * u) (2 * (v * v))
  have hmid : 2 * ((2 * u * v) * (2 * u * v)) = (2 * (u * u)) * (2 * (2 * (v * v))) := by
    calc
      2 * ((2 * u * v) * (2 * u * v))
          = 2 * ((2 * (u * v)) * (2 * (u * v))) := by rw [mul_assoc 2 u v]
      _ = 2 * ((2 * 2) * ((u * v) * (u * v))) := by rw [mul_four_reassoc 2 (u * v) 2 (u * v)]
      _ = 2 * ((2 * 2) * ((u * u) * (v * v))) := by rw [mul_four_reassoc u v u v]
      _ = (2 * (u * u)) * ((2 * 2) * (v * v)) := by
            rw [← mul_assoc 2 (2 * 2), mul_comm 2 (2 * 2), mul_assoc (2 * 2) 2,
                ← mul_assoc 2 (u * u) (v * v), mul_comm (2 * 2) (2 * (u * u) * (v * v)),
                mul_assoc (2 * (u * u)) (v * v) (2 * 2), mul_comm (v * v) (2 * 2)]
      _ = (2 * (u * u)) * (2 * (2 * (v * v))) := by rw [mul_assoc 2 2]
  calc
    (u * u + 2 * (v * v)) * (u * u + 2 * (v * v)) -
        2 * (2 * u * v * (2 * u * v)) -
        (u * u - 2 * (v * v)) * (u * u - 2 * (v * v))
      = ((u * u + 2 * (v * v)) * (u * u + 2 * (v * v)) -
          (u * u - 2 * (v * v)) * (u * u - 2 * (v * v))) -
        2 * (2 * u * v * (2 * u * v)) := sub_sub_comm_r _ _ _
    _ = (2 * (u * u)) * (2 * (2 * (v * v))) - (2 * (u * u)) * (2 * (2 * (v * v))) := by
          rw [hsq, hmid]
    _ = 0 := sub_self_r _

private theorem tac_hom_factor {R : Type} [CommRing R] (c D S : R)
    (hpell : S * S - 2 * (c * c) - D * D = 0) :
    2 * ((c * D) * (c * D) * (c * D) * (c * D)) +
      ((c * D) * (c * D)) * ((D * D) * (D * D)) -
      ((c * S) * (c * S)) * ((D * D) * (D * D)) = 0 := by
  have hS : 2 * (c * c) + D * D = S * S := by
    symm
    apply eq_of_sub_eq_zero_r
    rw [sub_eq_add_neg, neg_add_r, ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]
    exact hpell
  have h4 : (c * D) * (c * D) * (c * D) * (c * D) =
      (c * c) * ((c * c) * ((D * D) * (D * D))) := by
    calc
      (c * D) * (c * D) * (c * D) * (c * D)
          = ((c * D) * (c * D)) * ((c * D) * (c * D)) := by rw [mul_assoc]
      _ = ((c * c) * (D * D)) * ((c * c) * (D * D)) := by rw [mul_four_reassoc c D c D]
      _ = ((c * c) * (c * c)) * ((D * D) * (D * D)) := mul_four_reassoc _ _ _ _
      _ = (c * c) * ((c * c) * ((D * D) * (D * D))) := mul_assoc _ _ _
  have hP2 : (c * D) * (c * D) * ((D * D) * (D * D)) =
      ((c * c) * ((D * D) * (D * D))) * (D * D) := by
    rw [mul_four_reassoc c D c D, mul_assoc (c * c),
        mul_comm (D * D) ((D * D) * (D * D)), ← mul_assoc]
  have hQ2 : (c * S) * (c * S) * ((D * D) * (D * D)) =
      ((c * c) * ((D * D) * (D * D))) * (S * S) := by
    rw [mul_four_reassoc c S c S, mul_assoc (c * c),
        mul_comm (S * S) ((D * D) * (D * D)), ← mul_assoc]
  have hT1 : 2 * ((c * c) * ((c * c) * ((D * D) * (D * D)))) =
      ((c * c) * ((D * D) * (D * D))) * (2 * (c * c)) := by
    rw [← mul_assoc 2 (c * c), mul_comm]
  rw [h4, hT1, hP2, hQ2, ← left_distrib, hS, sub_self_r]

private theorem tac_param_id {R : Type} [CommRing R] (u v : R) :
    let p := tacParam u v
    tacHom p.1 p.2.1 p.2.2 = 0 := by
  dsimp [tacParam, tacHom]
  exact tac_hom_factor (2 * u * v) (u * u - 2 * (v * v)) (u * u + 2 * (v * v)) (pell_param_id u v)

/-! ### Part 2: Field lemmas for points at infinity and infinite valuations -/

private theorem one_ne_zero_f {k : Type} [Field k] : (1 : k) ≠ 0 := by
  intro h10
  obtain ⟨a, b, hab⟩ := exists_pair_ne k
  apply hab
  calc
    a = a * 1 := (mul_one a).symm
    _ = a * 0 := by rw [h10]
    _ = 0 := mul_zero a
    _ = b * 0 := (mul_zero b).symm
    _ = b * 1 := by rw [h10]
    _ = b := mul_one b

private theorem mul_ne_zero_f {k : Type} [Field k] {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b ≠ 0 := by
  intro hab
  apply hb
  calc
    b = 1 * b := (one_mul b).symm
    _ = (a⁻¹ * a) * b := by rw [mul_comm a⁻¹ a, GroupWithZero.mul_inv_cancel a ha]
    _ = a⁻¹ * (a * b) := mul_assoc _ _ _
    _ = a⁻¹ * 0 := by rw [hab]
    _ = 0 := mul_zero _

private theorem inv_ne_zero_f {k : Type} [Field k] {a : k} (ha : a ≠ 0) : a⁻¹ ≠ 0 := by
  intro hinv
  apply one_ne_zero_f (k := k)
  calc
    (1 : k) = a * a⁻¹ := (GroupWithZero.mul_inv_cancel a ha).symm
    _ = a * 0 := by rw [hinv]
    _ = 0 := mul_zero a

private theorem eq_zero_or_eq_zero_of_mul_eq_zero_f {k : Type} [Field k] {a b : k}
    (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    calc
      b = 1 * b := (one_mul b).symm
      _ = (a⁻¹ * a) * b := by rw [mul_comm a⁻¹ a, GroupWithZero.mul_inv_cancel a ha]
      _ = a⁻¹ * (a * b) := mul_assoc _ _ _
      _ = a⁻¹ * 0 := by rw [h]
      _ = 0 := mul_zero _

private theorem sqrt2_ne_neg {k : Type} [Field k] {s : k} (h2 : (2 : k) ≠ 0) (hs : s * s = 2) :
    s ≠ -s := by
  intro heq
  have hs0 : s ≠ 0 := by
    intro h0
    apply h2
    rw [← hs, h0, zero_mul]
  have h2s : (2 : k) * s = 0 := by
    rw [two_mul_r]
    have h1 : s + s = s + (-s) := congrArg (s + ·) heq
    rw [h1, add_neg_cancel_r]
  exact mul_ne_zero_f h2 hs0 h2s

private theorem sq_sub_two_sq_eq_zero {k : Type} [Field k] {s u v : k} (hs : s * s = 2)
    (h : u * u - 2 * (v * v) = 0) :
    projEq1 (u, v) (s, 1) ∨ projEq1 (u, v) (-s, 1) := by
  have hfac : (u - s * v) * (u + s * v) = 0 := by
    calc
      (u - s * v) * (u + s * v)
          = u * (u + s * v) - (s * v) * (u + s * v) := sub_mul_r _ _ _
      _ = (u * u + u * (s * v)) - ((s * v) * u + (s * v) * (s * v)) := by
            rw [left_distrib, left_distrib]
      _ = (u * u + u * (s * v)) + (-(u * (s * v)) + -((s * s) * (v * v))) := by
            rw [sub_eq_add_neg, neg_add_r, mul_comm (s * v) u, mul_four_reassoc]
      _ = u * u + -((s * s) * (v * v)) := by
            rw [add_assoc (u * u), ← add_assoc (u * (s * v)) (-(u * (s * v))),
                add_neg_cancel_r, zero_add]
      _ = u * u - 2 * (v * v) := by rw [hs, ← sub_eq_add_neg]
      _ = 0 := h
  rcases eq_zero_or_eq_zero_of_mul_eq_zero_f hfac with h1 | h2
  · left
    dsimp [projEq1]
    rw [mul_one]
    exact eq_of_sub_eq_zero_r h1
  · right
    dsimp [projEq1]
    rw [mul_one, neg_mul_r]
    exact eq_neg_of_add_eq_zero_r h2

private theorem tac_birational_inv_aux {k : Type} [Field k] (u v c D S : k)
    (hc_def : c = 2 * u * v) (hSD : S + D = 2 * (u * u))
    (hc : c ≠ 0) (hv : v ≠ 0) (hD : D ≠ 0) :
    (c * S * (D * D)⁻¹ + c * D * (D * D)⁻¹) *
      (c * D * (D * D)⁻¹ * (c * D * (D * D)⁻¹))⁻¹ = u * v⁻¹ := by
  have hR : D * D ≠ 0 := mul_ne_zero_f hD hD
  have hX : c * D * (D * D)⁻¹ ≠ 0 := mul_ne_zero_f (mul_ne_zero_f hc hD) (inv_ne_zero_f hR)
  have hX2 : c * D * (D * D)⁻¹ * (c * D * (D * D)⁻¹) ≠ 0 := mul_ne_zero_f hX hX
  have hXsq : c * D * (D * D)⁻¹ * (c * D * (D * D)⁻¹) = (c * c) * (D * D)⁻¹ := by
    calc
      c * D * (D * D)⁻¹ * (c * D * (D * D)⁻¹)
          = ((c * D) * (c * D)) * ((D * D)⁻¹ * (D * D)⁻¹) := mul_four_reassoc _ _ _ _
      _ = ((c * c) * (D * D)) * ((D * D)⁻¹ * (D * D)⁻¹) := by rw [mul_four_reassoc c D c D]
      _ = (c * c) * (((D * D) * (D * D)⁻¹) * (D * D)⁻¹) := by
            rw [mul_assoc (c * c), ← mul_assoc (D * D)]
      _ = (c * c) * (D * D)⁻¹ := by rw [GroupWithZero.mul_inv_cancel (D * D) hR, one_mul]
  have hYX : (c * S * (D * D)⁻¹ + c * D * (D * D)⁻¹) * v =
      u * (c * D * (D * D)⁻¹ * (c * D * (D * D)⁻¹)) := by
    have hLHS : (c * S * (D * D)⁻¹ + c * D * (D * D)⁻¹) * v =
        (2 * (c * (u * u)) * v) * (D * D)⁻¹ := by
      calc
        (c * S * (D * D)⁻¹ + c * D * (D * D)⁻¹) * v
            = ((c * S + c * D) * (D * D)⁻¹) * v := by rw [← right_distrib]
        _ = (c * (S + D)) * (D * D)⁻¹ * v := by rw [← left_distrib]
        _ = (c * (2 * (u * u))) * (D * D)⁻¹ * v := by rw [hSD]
        _ = (2 * (c * (u * u)) * v) * (D * D)⁻¹ := by
              rw [mul_assoc, mul_comm (D * D)⁻¹ v, ← mul_assoc,
                  ← mul_assoc c 2, mul_comm c 2, mul_assoc 2 c]
    have hcoef : 2 * (c * (u * u)) * v = u * (c * c) := by
      calc
        2 * (c * (u * u)) * v
            = c * (2 * ((u * u) * v)) := by
              rw [← mul_assoc 2 c, mul_comm 2 c, mul_assoc c 2,
                  mul_assoc c (2 * (u * u)) v, mul_assoc 2 (u * u) v]
        _ = c * (u * (2 * u * v)) := by
              have h1 : 2 * ((u * u) * v) = u * (2 * u * v) := by
                calc
                  2 * ((u * u) * v) = 2 * (u * (u * v)) := by rw [mul_assoc u u v]
                  _ = (2 * u) * (u * v) := (mul_assoc 2 u (u * v)).symm
                  _ = (u * 2) * (u * v) := by rw [mul_comm 2 u]
                  _ = u * (2 * (u * v)) := mul_assoc u 2 (u * v)
                  _ = u * (2 * u * v) := by rw [mul_assoc 2 u v]
              rw [h1]
        _ = u * (c * c) := by
              rw [← hc_def, ← mul_assoc c u c, mul_comm c u, mul_assoc u c c]
    rw [hLHS, hXsq, hcoef, mul_assoc]
  calc
    (c * S * (D * D)⁻¹ + c * D * (D * D)⁻¹) *
        (c * D * (D * D)⁻¹ * (c * D * (D * D)⁻¹))⁻¹
      = (c * S * (D * D)⁻¹ + c * D * (D * D)⁻¹) * (v * v⁻¹) *
        (c * D * (D * D)⁻¹ * (c * D * (D * D)⁻¹))⁻¹ := by
          rw [GroupWithZero.mul_inv_cancel v hv, mul_one]
    _ = ((c * S * (D * D)⁻¹ + c * D * (D * D)⁻¹) * v) *
        (c * D * (D * D)⁻¹ * (c * D * (D * D)⁻¹))⁻¹ * v⁻¹ := by
          rw [← mul_assoc _ v v⁻¹, mul_assoc _ v⁻¹ _, mul_comm v⁻¹ _, ← mul_assoc]
    _ = (u * (c * D * (D * D)⁻¹ * (c * D * (D * D)⁻¹))) *
        (c * D * (D * D)⁻¹ * (c * D * (D * D)⁻¹))⁻¹ * v⁻¹ := by rw [hYX]
    _ = u * ((c * D * (D * D)⁻¹ * (c * D * (D * D)⁻¹)) *
        (c * D * (D * D)⁻¹ * (c * D * (D * D)⁻¹))⁻¹) * v⁻¹ := by rw [mul_assoc u]
    _ = u * v⁻¹ := by rw [GroupWithZero.mul_inv_cancel _ hX2, mul_one]

private theorem tac_birational_inv {k : Type} [Field k] (u v : k)
    (h2 : (2 : k) ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hD : u * u - 2 * (v * v) ≠ 0) :
    let p := tacParam u v
    let X := p.1 * p.2.2⁻¹
    let Y := p.2.1 * p.2.2⁻¹
    (Y + X) * (X * X)⁻¹ = u * v⁻¹ := by
  dsimp [tacParam]
  have hc : 2 * u * v ≠ 0 := mul_ne_zero_f (mul_ne_zero_f h2 hu) hv
  have hSD : (u * u + 2 * (v * v)) + (u * u - 2 * (v * v)) = 2 * (u * u) := by
    rw [sub_eq_add_neg, add_assoc, ← add_assoc (2 * (v * v)) (u * u) (-(2 * (v * v))),
        add_comm (2 * (v * v)) (u * u), add_assoc (u * u), add_neg_cancel_r, add_zero,
        ← two_mul_r]
  exact tac_birational_inv_aux u v (2 * u * v) (u * u - 2 * (v * v)) (u * u + 2 * (v * v))
    rfl hSD hc hv hD

/-! ### Part 3: Integer Pell and tacnode sequences -/

private theorem pell_step_id (x y : Int) :
    (3 * x + 4 * y) * (3 * x + 4 * y) - 2 * ((2 * x + 3 * y) * (2 * x + 3 * y)) =
      x * x - 2 * (y * y) := by
  have h1 : (3 * x + 4 * y) * (3 * x + 4 * y) =
      9 * (x * x) + 24 * (x * y) + 16 * (y * y) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have a1 : 3 * x * (3 * x) = 9 * (x * x) := by
      rw [Int.mul_assoc, ← Int.mul_assoc x 3 x, Int.mul_comm x 3, Int.mul_assoc 3 x x,
          ← Int.mul_assoc]; rfl
    have a2 : 3 * x * (4 * y) = 12 * (x * y) := by
      rw [Int.mul_assoc, ← Int.mul_assoc x 4 y, Int.mul_comm x 4, Int.mul_assoc 4 x y,
          ← Int.mul_assoc]; rfl
    have a3 : 4 * y * (3 * x) = 12 * (x * y) := by
      rw [Int.mul_assoc, ← Int.mul_assoc y 3 x, Int.mul_comm y 3, Int.mul_assoc 3 y x,
          Int.mul_comm y x, ← Int.mul_assoc]; rfl
    have a4 : 4 * y * (4 * y) = 16 * (y * y) := by
      rw [Int.mul_assoc, ← Int.mul_assoc y 4 y, Int.mul_comm y 4, Int.mul_assoc 4 y y,
          ← Int.mul_assoc]; rfl
    rw [a1, a2, a3, a4]
    omega
  have h2 : (2 * x + 3 * y) * (2 * x + 3 * y) =
      4 * (x * x) + 12 * (x * y) + 9 * (y * y) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have b1 : 2 * x * (2 * x) = 4 * (x * x) := by
      rw [Int.mul_assoc, ← Int.mul_assoc x 2 x, Int.mul_comm x 2, Int.mul_assoc 2 x x,
          ← Int.mul_assoc]; rfl
    have b2 : 2 * x * (3 * y) = 6 * (x * y) := by
      rw [Int.mul_assoc, ← Int.mul_assoc x 3 y, Int.mul_comm x 3, Int.mul_assoc 3 x y,
          ← Int.mul_assoc]; rfl
    have b3 : 3 * y * (2 * x) = 6 * (x * y) := by
      rw [Int.mul_assoc, ← Int.mul_assoc y 2 x, Int.mul_comm y 2, Int.mul_assoc 2 y x,
          Int.mul_comm y x, ← Int.mul_assoc]; rfl
    have b4 : 3 * y * (3 * y) = 9 * (y * y) := by
      rw [Int.mul_assoc, ← Int.mul_assoc y 3 y, Int.mul_comm y 3, Int.mul_assoc 3 y y,
          ← Int.mul_assoc]; rfl
    rw [b1, b2, b3, b4]
    omega
  rw [h1, h2]
  omega

private theorem pell_seq_props (n : Nat) :
    (pellSeq n).1 * (pellSeq n).1 - 2 * ((pellSeq n).2 * (pellSeq n).2) = 1 ∧
    1 ≤ (pellSeq n).1 ∧ 0 ≤ (pellSeq n).2 := by
  induction n with
  | zero =>
      dsimp [pellSeq]
      omega
  | succ k ih =>
      obtain ⟨heq, hx, hy⟩ := ih
      dsimp [pellSeq]
      refine ⟨?_, by omega, by omega⟩
      rw [pell_step_id]
      exact heq

/-! ### Main theorem assembly -/

private theorem proof_main : type_of% @OMA.S_mo_295336.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · -- Part 1a: Pell parametrization identity
    intro R _ u v
    exact pell_param_id u v
  · -- Part 1b: Smooth-at-infinity Pell conic: 2 points at infinity & 2 infinite valuations
    intro k _ s h2 hs
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hproj
      exact sqrt2_ne_neg h2 hs (by simpa [projEq2, mul_one] using hproj.1)
    · intro X Y _ hhom
      dsimp [pellHom] at hhom
      rw [mul_zero, sub_zero_r] at hhom
      rcases sq_sub_two_sq_eq_zero hs hhom with h1 | h2'
      · left
        refine ⟨h1, ?_, ?_⟩ <;> simp
      · right
        refine ⟨h2', ?_, ?_⟩ <;> simp
    · intro hproj
      exact sqrt2_ne_neg h2 hs (by simpa [projEq1, mul_one] using hproj)
    · intro u v _ hR
      dsimp [pellParam] at hR
      exact sq_sub_two_sq_eq_zero hs hR
  · -- Part 1c: Infinite integer Pell family
    intro n
    obtain ⟨heq, hx, hy⟩ := pell_seq_props n
    refine ⟨heq, ?_⟩
    dsimp [pellSeq]
    omega
  · -- Part 2a: Tacnode parametrization identity
    intro R _ u v
    exact tac_param_id u v
  · -- Part 2b: Explicit birational inverse t = (Y + X) / X² = u / v
    intro k _ u v h2 hu hv hD
    exact tac_birational_inv u v h2 hu hv hD
  · -- Part 2c: Unique projective point at infinity (0 : 1 : 0) on F_tac = 0
    intro k _ h2
    refine ⟨?_, ?_⟩
    · dsimp [tacHom]
      rw [zero_mul, zero_mul, zero_mul, mul_zero, mul_zero, add_zero, sub_zero_r]
    · intro X Y _ hhom
      dsimp [tacHom] at hhom
      rw [zero_mul, mul_zero, mul_zero, add_zero, sub_zero_r] at hhom
      have hX4 : X * X * X * X = 0 := by
        rcases eq_zero_or_eq_zero_of_mul_eq_zero_f hhom with h20 | h4
        · exact absurd h20 h2
        · exact h4
      have hX2 : X * X = 0 := by
        rw [mul_assoc (X * X) X X] at hX4
        rcases eq_zero_or_eq_zero_of_mul_eq_zero_f hX4 with h | h <;> exact h
      have hX : X = 0 := by
        rcases eq_zero_or_eq_zero_of_mul_eq_zero_f hX2 with h | h <;> exact h
      subst hX
      refine ⟨?_, ?_, ?_⟩ <;> simp
  · -- Part 2d: Two distinct infinite valuations (±s : 1) ∈ C_∞
    intro k _ s h2 hs
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [tacParam]
      rw [hs, mul_one, mul_one, sub_self_r, zero_mul]
    · dsimp [tacParam]
      rw [neg_mul_neg_r, hs, mul_one, mul_one, sub_self_r, zero_mul]
    · intro hproj
      exact sqrt2_ne_neg h2 hs (by simpa [projEq1, mul_one] using hproj)
    · intro u v _ hR
      dsimp [tacParam] at hR
      have hD0 : u * u - 2 * (v * v) = 0 := by
        rcases eq_zero_or_eq_zero_of_mul_eq_zero_f hR with h | h <;> exact h
      exact sq_sub_two_sq_eq_zero hs hD0
  · -- Part 2e: Infinitely many distinct integer solutions to Y² = X² (2 X² + 1)
    intro n
    obtain ⟨heq, hx, hy⟩ := pell_seq_props n
    refine ⟨?_, ?_⟩
    · dsimp [tacIntSeq]
      have hxsq : (pellSeq n).1 * (pellSeq n).1 =
          2 * ((pellSeq n).2 * (pellSeq n).2) + 1 := by omega
      rw [← hxsq, Int.mul_assoc, ← Int.mul_assoc (pellSeq n).1 (pellSeq n).2 (pellSeq n).1,
          Int.mul_comm (pellSeq n).1 (pellSeq n).2,
          Int.mul_assoc (pellSeq n).2 (pellSeq n).1 (pellSeq n).1, ← Int.mul_assoc]
    · dsimp [tacIntSeq, pellSeq]
      omega

end Mo295336Proof

theorem OMA.solution : type_of% @OMA.S_mo_295336.main :=
  Mo295336Proof.proof_main
