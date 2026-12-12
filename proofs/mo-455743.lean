import OMAStatements.S_mo_455743

open OMA.S_mo_455743

namespace Mo455743Proof

/-! ### Part 0: Self-contained CommRing helpers -/

private theorem add_neg_cancel_r {R : Type} [CommRing R] (a : R) : a + -a = 0 := by
  rw [add_comm, neg_add_cancel]

private theorem add_right_cancel_r {R : Type} [CommRing R] {a b c : R} (h : a + c = b + c) :
    a = b := by
  have h1 : (a + c) + -c = (b + c) + -c := congrArg (· + -c) h
  rw [add_assoc, add_assoc, add_neg_cancel_r, add_zero, add_zero] at h1
  exact h1

private theorem add_left_cancel_r {R : Type} [CommRing R] {a b c : R} (h : c + a = c + b) :
    a = b := by
  apply add_right_cancel_r (c := c)
  rw [add_comm a c, add_comm b c]
  exact h

private theorem eq_neg_of_add_eq_zero_r {R : Type} [CommRing R] {a b : R} (h : a + b = 0) :
    a = -b := by
  apply add_right_cancel_r (c := b)
  rw [h, neg_add_cancel]

private theorem neg_mul_r {R : Type} [CommRing R] (a b : R) : (-a) * b = -(a * b) := by
  apply eq_neg_of_add_eq_zero_r
  rw [← right_distrib, neg_add_cancel, zero_mul]

private theorem mul_neg_r {R : Type} [CommRing R] (a b : R) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul_r, mul_comm]

private theorem sub_self_r {R : Type} [CommRing R] (a : R) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel_r]

private theorem sub_add_cancel_r {R : Type} [CommRing R] (a b : R) : (a - b) + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

private theorem add_sub_cancel_left_r {R : Type} [CommRing R] (a b : R) : (a + b) - a = b := by
  rw [sub_eq_add_neg, add_comm a b, add_assoc, add_neg_cancel_r, add_zero]

private theorem eq_of_sub_eq_zero_r {R : Type} [CommRing R] {a b : R} (h : a - b = 0) : a = b := by
  have h1 : (a - b) + b = 0 + b := congrArg (· + b) h
  rw [sub_add_cancel_r, zero_add] at h1
  exact h1

private theorem sub_mul_r {R : Type} [CommRing R] (a b c : R) :
    (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul_r, ← sub_eq_add_neg]

private theorem mul_sub_r {R : Type} [CommRing R] (a b c : R) :
    a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg_r, ← sub_eq_add_neg]

private theorem intCast_zero_r {R : Type} [CommRing R] : ((0 : Int) : R) = 0 := by
  calc
    ((0 : Int) : R) = ((0 : Nat) : R) := AddGroupWithOne.intCast_ofNat 0
    _ = 0 := AddMonoidWithOne.natCast_zero

private theorem add_four_reassoc {R : Type} [CommRing R] (a b c d : R) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [add_assoc, ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc]

private theorem add_six_reassoc {R : Type} [CommRing R] (a1 a2 b1 b2 c1 c2 : R) :
    ((a1 + a2) + (b1 + b2)) + (c1 + c2) =
      (a1 + b1 + c1) + (a2 + b2 + c2) := by
  rw [add_four_reassoc a1 a2 b1 b2, add_four_reassoc (a1 + b1) (a2 + b2) c1 c2]

private theorem add_seven_reassoc {R : Type} [CommRing R]
    (x1 x2 x3 x4 x5 x6 x7 : R) :
    (x1 + (x2 + x3 + x4)) + (x5 + x6 + x7) =
      ((x1 + x2 + x5) + x3) + (x6 + x4 + x7) := by
  calc
    (x1 + (x2 + x3 + x4)) + (x5 + x6 + x7)
        = ((x1 + x2) + (x3 + x4)) + ((x5 + x6) + x7) := by
          rw [add_assoc x2 x3 x4, ← add_assoc x1 x2 (x3 + x4)]
    _ = (((x1 + x2) + x5) + (x3 + x4)) + (x6 + x7) := by
          rw [← add_assoc ((x1 + x2) + (x3 + x4)) (x5 + x6) x7,
              ← add_assoc ((x1 + x2) + (x3 + x4)) x5 x6,
              add_assoc (x1 + x2) (x3 + x4) x5, add_comm (x3 + x4) x5,
              ← add_assoc (x1 + x2) x5 (x3 + x4), add_assoc _ x6 x7]
    _ = ((x1 + x2 + x5) + x3) + (x4 + (x6 + x7)) := by
          rw [← add_assoc (x1 + x2 + x5) x3 x4, add_assoc ((x1 + x2 + x5) + x3) x4 (x6 + x7)]
    _ = ((x1 + x2 + x5) + x3) + (x6 + x4 + x7) := by
          rw [← add_assoc x4 x6 x7, add_comm x4 x6]

/-! ### Part 1: Ring homomorphism preservation and square-zero-mod-k characterization -/

private theorem ringHom_map_zero {R A : Type} [CommRing R] [CommRing A] {f : R → A}
    (hf : IsRingHom f) : f 0 = 0 := by
  apply add_left_cancel_r (c := f 0)
  rw [← hf.2.1 0 0, add_zero, add_zero]

private theorem ringHom_map_neg {R A : Type} [CommRing R] [CommRing A] {f : R → A}
    (hf : IsRingHom f) (x : R) : f (-x) = -(f x) := by
  apply eq_neg_of_add_eq_zero_r
  rw [← hf.2.1 (-x) x, neg_add_cancel, ringHom_map_zero hf]

private theorem ringHom_map_sub {R A : Type} [CommRing R] [CommRing A] {f : R → A}
    (hf : IsRingHom f) (x y : R) : f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, hf.2.1, ringHom_map_neg hf]

private theorem ringHom_map_natCast {R A : Type} [CommRing R] [CommRing A] {f : R → A}
    (hf : IsRingHom f) (n : Nat) : f (n : R) = (n : A) := by
  induction n with
  | zero =>
      calc
        f ((0 : Nat) : R) = f 0 := congrArg f AddMonoidWithOne.natCast_zero
        _ = 0 := ringHom_map_zero hf
        _ = ((0 : Nat) : A) := AddMonoidWithOne.natCast_zero.symm
  | succ m ih =>
      calc
        f ((m + 1 : Nat) : R) = f ((m : R) + 1) := congrArg f (AddMonoidWithOne.natCast_succ m)
        _ = f (m : R) + f 1 := hf.2.1 _ _
        _ = (m : A) + 1 := by rw [ih, hf.1]
        _ = ((m + 1 : Nat) : A) := (AddMonoidWithOne.natCast_succ m).symm

private theorem ringHom_map_intCast {R A : Type} [CommRing R] [CommRing A] {f : R → A}
    (hf : IsRingHom f) (k : Int) : f (k : R) = (k : A) := by
  cases k with
  | ofNat n =>
      calc
        f ((Int.ofNat n : Int) : R) = f (n : R) := congrArg f (AddGroupWithOne.intCast_ofNat n)
        _ = (n : A) := ringHom_map_natCast hf n
        _ = ((Int.ofNat n : Int) : A) := (AddGroupWithOne.intCast_ofNat n).symm
  | negSucc n =>
      calc
        f ((Int.negSucc n : Int) : R) = f (-((n + 1 : Nat) : R)) :=
          congrArg f (AddGroupWithOne.intCast_negSucc n)
        _ = -(f ((n + 1 : Nat) : R)) := ringHom_map_neg hf _
        _ = -((n + 1 : Nat) : A) := congrArg Neg.neg (ringHom_map_natCast hf (n + 1))
        _ = ((Int.negSucc n : Int) : A) := (AddGroupWithOne.intCast_negSucc n).symm

private theorem sqZeroMod_iff_preimage {R A : Type} [CommRing R] [CommRing A] (k : Int)
    (f : R → A) (hf : IsRingHom f) (hsurj : ∀ a : A, ∃ r : R, f r = a) :
    IsSqZeroMod k f ↔
      ∀ a b : R, (∃ x : A, f a = (k : A) * x) → (∃ y : A, f b = (k : A) * y) →
        ∃ r : R, a * b = (k : R) * r := by
  constructor
  · intro hsq a b ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨r₁, hr₁⟩ := hsurj x
    obtain ⟨r₂, hr₂⟩ := hsurj y
    let a' : R := a - (k : R) * r₁
    let b' : R := b - (k : R) * r₂
    have ha' : f a' = 0 := by
      dsimp [a']
      rw [ringHom_map_sub hf, hf.2.2, ringHom_map_intCast hf, hr₁, hx, sub_self_r]
    have hb' : f b' = 0 := by
      dsimp [b']
      rw [ringHom_map_sub hf, hf.2.2, ringHom_map_intCast hf, hr₂, hy, sub_self_r]
    obtain ⟨r₀, hr₀⟩ := hsq a' b' ha' hb'
    refine ⟨r₀ + (a' * r₂ + (r₁ * b' + (k : R) * (r₁ * r₂))), ?_⟩
    have ha : a = a' + (k : R) * r₁ := (sub_add_cancel_r a ((k : R) * r₁)).symm
    have hb : b = b' + (k : R) * r₂ := (sub_add_cancel_r b ((k : R) * r₂)).symm
    calc
      a * b = (a' + (k : R) * r₁) * (b' + (k : R) * r₂) := by rw [← ha, ← hb]
      _ = (a' * b' + a' * ((k : R) * r₂)) +
          (((k : R) * r₁) * b' + ((k : R) * r₁) * ((k : R) * r₂)) := by
            rw [right_distrib, left_distrib, left_distrib]
      _ = (k : R) * r₀ + ((k : R) * (a' * r₂) +
          ((k : R) * (r₁ * b') + (k : R) * ((k : R) * (r₁ * r₂)))) := by
            rw [hr₀, add_assoc]
            have t1 : a' * ((k : R) * r₂) = (k : R) * (a' * r₂) := by
              rw [← mul_assoc, mul_comm a' (k : R), mul_assoc]
            have t2 : ((k : R) * r₁) * b' = (k : R) * (r₁ * b') := mul_assoc _ _ _
            have t3 : ((k : R) * r₁) * ((k : R) * r₂) = (k : R) * ((k : R) * (r₁ * r₂)) := by
              rw [mul_assoc (k : R) r₁, ← mul_assoc r₁ (k : R) r₂, mul_comm r₁ (k : R),
                  mul_assoc (k : R) r₁ r₂]
            rw [t1, t2, t3]
      _ = (k : R) * (r₀ + (a' * r₂ + (r₁ * b' + (k : R) * (r₁ * r₂)))) := by
            rw [left_distrib, left_distrib, left_distrib]
  · intro hpre a b ha hb
    exact hpre a b ⟨0, by rw [ha, mul_zero]⟩ ⟨0, by rw [hb, mul_zero]⟩

private theorem sqZeroMod_action_mod {R A : Type} [CommRing R] [CommRing A] (k : Int)
    (f : R → A) (hf : IsRingHom f) (hsq : IsSqZeroMod k f)
    (r₁ r₂ a : R) (hr : f r₁ = f r₂) (ha : f a = 0) :
    ∃ r : R, r₁ * a - r₂ * a = (k : R) * r := by
  have hdiff : f (r₁ - r₂) = 0 := by
    rw [ringHom_map_sub hf, hr, sub_self_r]
  obtain ⟨r, h⟩ := hsq (r₁ - r₂) a hdiff ha
  refine ⟨r, ?_⟩
  rw [← sub_mul_r]
  exact h

/-! ### Part 2: Canonical split extension R_k(A) = A[x]/(x² - k x) -/

private theorem sqModMul_assoc {A : Type} [CommRing A] (k : Int) (p q r : A × A) :
    sqModMul k (sqModMul k p q) r = sqModMul k p (sqModMul k q r) := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  rcases r with ⟨e, f⟩
  dsimp [sqModMul]
  apply Prod.ext
  · exact mul_assoc a c e
  · simp only [left_distrib, right_distrib]
    have t1 : a * c * f = a * (c * f) := mul_assoc a c f
    have t2 : a * d * e = a * (d * e) := mul_assoc a d e
    have t3 : b * c * e = b * (c * e) := mul_assoc b c e
    have m1 : (k : A) * (a * d * f) = a * ((k : A) * (d * f)) := by
      rw [← mul_assoc (k : A) (a * d), ← mul_assoc (k : A) a d, mul_comm (k : A) a,
          mul_assoc a (k : A) d, mul_assoc a ((k : A) * d) f, mul_assoc (k : A) d f]
    have m2 : (k : A) * (b * c * f) = (k : A) * (b * (c * f)) := by rw [mul_assoc b c f]
    have m3 : (k : A) * (b * d) * e = (k : A) * (b * (d * e)) := by
      rw [mul_assoc (k : A) (b * d) e, mul_assoc b d e]
    have m4 : (k : A) * ((k : A) * (b * d) * f) = (k : A) * (b * ((k : A) * (d * f))) := by
      rw [mul_assoc (k : A) (b * d) f, mul_assoc b d f,
          ← mul_assoc (k : A) b (d * f), mul_comm (k : A) b, mul_assoc b (k : A) (d * f)]
    rw [t1, t2, t3, m1, m2, m3, m4]
    exact add_seven_reassoc
      (a * (c * f)) (a * (d * e)) (b * (c * e)) ((k : A) * (b * (d * e)))
      (a * ((k : A) * (d * f))) ((k : A) * (b * (c * f)))
      ((k : A) * (b * ((k : A) * (d * f))))

private theorem sqModMul_comm {A : Type} [CommRing A] (k : Int) (p q : A × A) :
    sqModMul k p q = sqModMul k q p := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  dsimp [sqModMul]
  apply Prod.ext
  · exact mul_comm a c
  · rw [mul_comm a d, mul_comm b c, add_comm (d * a) (c * b), mul_comm b d]

private theorem sqModMul_one_left {A : Type} [CommRing A] (k : Int) (p : A × A) :
    sqModMul k (1, 0) p = p := by
  rcases p with ⟨a, b⟩
  dsimp [sqModMul]
  apply Prod.ext
  · exact one_mul a
  · dsimp
    rw [one_mul, zero_mul, add_zero, zero_mul, mul_zero, add_zero]

private theorem sqModMul_distrib {A : Type} [CommRing A] (k : Int) (p q r : A × A) :
    sqModMul k p (sqModAdd q r) = sqModAdd (sqModMul k p q) (sqModMul k p r) := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨c1, d1⟩
  rcases r with ⟨c2, d2⟩
  dsimp [sqModMul, sqModAdd]
  apply Prod.ext
  · exact left_distrib a c1 c2
  · rw [left_distrib a d1 d2, left_distrib b c1 c2, left_distrib b d1 d2, left_distrib (k : A)]
    exact add_six_reassoc (a * d1) (a * d2) (b * c1) (b * c2)
      ((k : A) * (b * d1)) ((k : A) * (b * d2))

private theorem kDeriv_to_end {A : Type} [CommRing A] (k : Int) (d : A → A)
    (hd : IsKDeriv k d) :
    IsRingHom (fun a : A => a + (k : A) * d a) ∧
    ∀ a : A, ∃ b : A, (a + (k : A) * d a) - a = (k : A) * b := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · dsimp only
    rw [hd.1, mul_zero, add_zero]
  · intro a b
    dsimp only
    rw [hd.2.1 a b, left_distrib]
    exact add_four_reassoc a b ((k : A) * d a) ((k : A) * d b)
  · intro a b
    dsimp only
    rw [hd.2.2 a b]
    calc
      a * b + (k : A) * (a * d b + b * d a + (k : A) * (d a * d b))
          = a * b + (((k : A) * (a * d b) + (k : A) * (b * d a)) +
              (k : A) * ((k : A) * (d a * d b))) := by
            rw [left_distrib, left_distrib]
      _ = (a * b + a * ((k : A) * d b)) +
          (((k : A) * d a) * b + ((k : A) * d a) * ((k : A) * d b)) := by
            have t1 : (k : A) * (a * d b) = a * ((k : A) * d b) := by
              rw [← mul_assoc, mul_comm (k : A) a, mul_assoc]
            have t2 : (k : A) * (b * d a) = ((k : A) * d a) * b := by
              rw [mul_comm b (d a), ← mul_assoc]
            have t3 : (k : A) * ((k : A) * (d a * d b)) =
                ((k : A) * d a) * ((k : A) * d b) := by
              rw [mul_assoc (k : A) (d a), ← mul_assoc (d a) (k : A) (d b),
                  mul_comm (d a) (k : A), mul_assoc (k : A) (d a) (d b)]
            rw [t1, t2, t3, ← add_assoc, ← add_assoc, add_assoc (a * b + a * ((k : A) * d b))]
      _ = (a + (k : A) * d a) * (b + (k : A) * d b) := by
            rw [right_distrib, left_distrib, left_distrib]
  · intro a
    exact ⟨d a, add_sub_cancel_left_r a ((k : A) * d a)⟩

private theorem end_to_kDeriv {A : Type} [CommRing A] (k : Int)
    (htf : ∀ x : A, (k : A) * x = 0 → x = 0)
    (φ b : A → A) (hφ : IsRingHom φ) (hb : ∀ a : A, φ a - a = (k : A) * b a) :
    IsKDeriv k b ∧ ∀ d : A → A, (∀ a : A, φ a = a + (k : A) * d a) → d = b := by
  have hφ_eq : ∀ a : A, φ a = a + (k : A) * b a := by
    intro a
    calc
      φ a = (φ a - a) + a := (sub_add_cancel_r (φ a) a).symm
      _ = (k : A) * b a + a := by rw [hb a]
      _ = a + (k : A) * b a := add_comm _ _
  have hcancel : ∀ x y : A, (k : A) * x = (k : A) * y → x = y := by
    intro x y hxy
    apply eq_of_sub_eq_zero_r
    apply htf
    rw [mul_sub_r, hxy, sub_self_r]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · apply htf
    rw [← hb 1, hφ.1, sub_self_r]
  · intro a c
    apply hcancel
    rw [left_distrib, ← hb (a + c), ← hb a, ← hb c, hφ.2.1 a c]
    apply eq_of_sub_eq_zero_r
    have h1 : (φ a + φ c) - (a + c) = (φ a - a) + (φ c - c) := by
      apply add_right_cancel_r (c := a + c)
      rw [sub_add_cancel_r, add_four_reassoc (φ a - a) (φ c - c) a c,
          sub_add_cancel_r, sub_add_cancel_r]
    rw [h1, sub_self_r]
  · intro a c
    apply hcancel
    rw [← hb (a * c), hφ.2.2 a c, hφ_eq a, hφ_eq c]
    have hexp : (a + (k : A) * b a) * (c + (k : A) * b c) =
        a * c + (k : A) * (a * b c + c * b a + (k : A) * (b a * b c)) := by
      rw [right_distrib, left_distrib, left_distrib, left_distrib, left_distrib]
      have t1 : a * ((k : A) * b c) = (k : A) * (a * b c) := by
        rw [← mul_assoc, mul_comm a (k : A), mul_assoc]
      have t2 : ((k : A) * b a) * c = (k : A) * (c * b a) := by
        rw [mul_assoc (k : A) (b a) c, mul_comm (b a) c]
      have t3 : ((k : A) * b a) * ((k : A) * b c) =
          (k : A) * ((k : A) * (b a * b c)) := by
        rw [mul_assoc (k : A) (b a), ← mul_assoc (b a) (k : A) (b c),
            mul_comm (b a) (k : A), mul_assoc (k : A) (b a) (b c)]
      rw [t1, t2, t3, add_assoc (a * c), ← add_assoc ((k : A) * (a * b c))]
    rw [hexp, add_sub_cancel_left_r]
  · intro d hd
    funext a
    apply hcancel
    have hda : (k : A) * d a = φ a - a := by
      rw [hd a, add_sub_cancel_left_r]
    rw [hda, hb a]

/-! ### Part 3: Linearity at k = 0 vs. Trunc3 = Z[x]/(x³) obstruction for k ≠ 0 -/

private theorem kDeriv_zero_linear {A : Type} [CommRing A] (d₁ d₂ : A → A) (c : A)
    (h1 : IsKDeriv 0 d₁) (h2 : IsKDeriv 0 d₂) :
    IsKDeriv 0 (fun a => d₁ a + d₂ a) ∧ IsKDeriv 0 (fun a => c * d₁ a) := by
  have hz : ((0 : Int) : A) = 0 := intCast_zero_r
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · dsimp only
    rw [h1.1, h2.1, add_zero]
  · intro a b
    dsimp only
    rw [h1.2.1 a b, h2.2.1 a b]
    exact add_four_reassoc (d₁ a) (d₁ b) (d₂ a) (d₂ b)
  · intro a b
    dsimp only
    rw [h1.2.2 a b, h2.2.2 a b, hz, zero_mul, add_zero, zero_mul, add_zero,
        zero_mul, add_zero, left_distrib, left_distrib]
    exact add_four_reassoc (a * d₁ b) (b * d₁ a) (a * d₂ b) (b * d₂ a)
  · dsimp only
    rw [h1.1, mul_zero]
  · intro a b
    dsimp only
    rw [h1.2.1 a b, left_distrib]
  · intro a b
    dsimp only
    rw [h1.2.2 a b, hz, zero_mul, add_zero, zero_mul, add_zero, left_distrib]
    have t1 : c * (a * d₁ b) = a * (c * d₁ b) := by
      rw [← mul_assoc, mul_comm c a, mul_assoc]
    have t2 : c * (b * d₁ a) = b * (c * d₁ a) := by
      rw [← mul_assoc, mul_comm c b, mul_assoc]
    rw [t1, t2]

private structure Trunc3 where
  a : Int
  b : Int
  c : Int

private theorem Trunc3.ext {p q : Trunc3} (ha : p.a = q.a) (hb : p.b = q.b) (hc : p.c = q.c) :
    p = q := by
  cases p; cases q
  dsimp at ha hb hc
  subst ha; subst hb; subst hc
  rfl

private def Trunc3.add (p q : Trunc3) : Trunc3 :=
  ⟨p.a + q.a, p.b + q.b, p.c + q.c⟩

private def Trunc3.neg (p : Trunc3) : Trunc3 :=
  ⟨-p.a, -p.b, -p.c⟩

private def Trunc3.sub (p q : Trunc3) : Trunc3 :=
  ⟨p.a - q.a, p.b - q.b, p.c - q.c⟩

private def Trunc3.mul (p q : Trunc3) : Trunc3 :=
  ⟨p.a * q.a, p.a * q.b + p.b * q.a, p.a * q.c + p.b * q.b + p.c * q.a⟩

private theorem Trunc3.add_assoc_aux (p q r : Trunc3) :
    Trunc3.add (Trunc3.add p q) r = Trunc3.add p (Trunc3.add q r) := by
  apply Trunc3.ext <;> dsimp [Trunc3.add] <;> omega

private theorem Trunc3.mul_assoc_aux (p q r : Trunc3) :
    Trunc3.mul (Trunc3.mul p q) r = Trunc3.mul p (Trunc3.mul q r) := by
  apply Trunc3.ext <;> dsimp [Trunc3.mul]
  · exact Int.mul_assoc p.a q.a r.a
  · rw [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    omega
  · rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add,
        Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    omega

private theorem Trunc3.one_mul_aux (p : Trunc3) : Trunc3.mul ⟨1, 0, 0⟩ p = p := by
  apply Trunc3.ext <;> dsimp [Trunc3.mul] <;> simp

private theorem Trunc3.mul_one_aux (p : Trunc3) : Trunc3.mul p ⟨1, 0, 0⟩ = p := by
  apply Trunc3.ext <;> dsimp [Trunc3.mul] <;> simp

private theorem Trunc3.zero_mul_aux (p : Trunc3) : Trunc3.mul ⟨0, 0, 0⟩ p = ⟨0, 0, 0⟩ := by
  apply Trunc3.ext <;> dsimp [Trunc3.mul] <;> simp

private theorem Trunc3.mul_zero_aux (p : Trunc3) : Trunc3.mul p ⟨0, 0, 0⟩ = ⟨0, 0, 0⟩ := by
  apply Trunc3.ext <;> dsimp [Trunc3.mul] <;> simp

private theorem Trunc3.left_distrib_aux (p q r : Trunc3) :
    Trunc3.mul p (Trunc3.add q r) = Trunc3.add (Trunc3.mul p q) (Trunc3.mul p r) := by
  apply Trunc3.ext <;> dsimp [Trunc3.mul, Trunc3.add]
  · exact Int.mul_add p.a q.a r.a
  · rw [Int.mul_add, Int.mul_add]; omega
  · rw [Int.mul_add, Int.mul_add, Int.mul_add]; omega

private theorem Trunc3.right_distrib_aux (p q r : Trunc3) :
    Trunc3.mul (Trunc3.add p q) r = Trunc3.add (Trunc3.mul p r) (Trunc3.mul q r) := by
  apply Trunc3.ext <;> dsimp [Trunc3.mul, Trunc3.add]
  · exact Int.add_mul p.a q.a r.a
  · rw [Int.add_mul, Int.add_mul]; omega
  · rw [Int.add_mul, Int.add_mul, Int.add_mul]; omega

private theorem Trunc3.mul_comm_aux (p q : Trunc3) :
    Trunc3.mul p q = Trunc3.mul q p := by
  apply Trunc3.ext <;> dsimp [Trunc3.mul]
  · exact Int.mul_comm p.a q.a
  · rw [Int.mul_comm p.a q.b, Int.mul_comm p.b q.a, Int.add_comm]
  · rw [Int.mul_comm p.a q.c, Int.mul_comm p.b q.b, Int.mul_comm p.c q.a]; omega

private instance : CommRing Trunc3 where
  add := Trunc3.add
  zero := ⟨0, 0, 0⟩
  neg := Trunc3.neg
  sub := Trunc3.sub
  mul := Trunc3.mul
  one := ⟨1, 0, 0⟩
  nsmul n p := ⟨(n : Int) * p.a, (n : Int) * p.b, (n : Int) * p.c⟩
  zsmul z p := ⟨z * p.a, z * p.b, z * p.c⟩
  natCast n := ⟨(n : Int), 0, 0⟩
  intCast z := ⟨z, 0, 0⟩
  add_assoc := Trunc3.add_assoc_aux
  zero_add p := by apply Trunc3.ext <;> change 0 + _ = _ <;> omega
  add_zero p := by apply Trunc3.ext <;> change _ + 0 = _ <;> omega
  add_comm p q := by apply Trunc3.ext <;> change _ + _ = _ + _ <;> omega
  neg_add_cancel p := by apply Trunc3.ext <;> change -_ + _ = 0 <;> omega
  sub_eq_add_neg p q := by apply Trunc3.ext <;> change _ - _ = _ + -_ <;> omega
  nsmul_zero p := by apply Trunc3.ext <;> change (0 : Int) * _ = 0 <;> omega
  nsmul_succ n p := by
    apply Trunc3.ext
    · change ((n + 1 : Nat) : Int) * p.a = (n : Int) * p.a + p.a
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
    · change ((n + 1 : Nat) : Int) * p.b = (n : Int) * p.b + p.b
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
    · change ((n + 1 : Nat) : Int) * p.c = (n : Int) * p.c + p.c
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
  zsmul_zero' p := by apply Trunc3.ext <;> change (0 : Int) * _ = 0 <;> omega
  zsmul_succ' n p := by
    apply Trunc3.ext
    · change Int.ofNat n.succ * p.a = Int.ofNat n * p.a + p.a
      rw [show Int.ofNat n.succ = Int.ofNat n + 1 from rfl, Int.add_mul, Int.one_mul]
    · change Int.ofNat n.succ * p.b = Int.ofNat n * p.b + p.b
      rw [show Int.ofNat n.succ = Int.ofNat n + 1 from rfl, Int.add_mul, Int.one_mul]
    · change Int.ofNat n.succ * p.c = Int.ofNat n * p.c + p.c
      rw [show Int.ofNat n.succ = Int.ofNat n + 1 from rfl, Int.add_mul, Int.one_mul]
  zsmul_neg' n p := by
    apply Trunc3.ext
    · change Int.negSucc n * p.a = -(Int.ofNat n.succ * p.a)
      rw [Int.negSucc_eq, Int.neg_mul]; rfl
    · change Int.negSucc n * p.b = -(Int.ofNat n.succ * p.b)
      rw [Int.negSucc_eq, Int.neg_mul]; rfl
    · change Int.negSucc n * p.c = -(Int.ofNat n.succ * p.c)
      rw [Int.negSucc_eq, Int.neg_mul]; rfl
  mul_assoc := Trunc3.mul_assoc_aux
  one_mul := Trunc3.one_mul_aux
  mul_one := Trunc3.mul_one_aux
  zero_mul := Trunc3.zero_mul_aux
  mul_zero := Trunc3.mul_zero_aux
  left_distrib := Trunc3.left_distrib_aux
  right_distrib := Trunc3.right_distrib_aux
  mul_comm := Trunc3.mul_comm_aux
  natCast_zero := rfl
  natCast_succ n := by
    apply Trunc3.ext
    · exact Int.natCast_succ n
    · rfl
    · rfl
  intCast_ofNat _ := rfl
  intCast_negSucc n := by
    apply Trunc3.ext
    · exact Int.negSucc_eq n
    · rfl
    · rfl

private theorem kDeriv_nonlinear_witness (k : Int) (hk : k ≠ 0) :
    ∃ (A : Type) (_ : CommRing A) (d : A → A),
      IsKDeriv k d ∧ ¬ IsKDeriv k (fun a => d a + d a) := by
  let d : Trunc3 → Trunc3 := fun p => ⟨0, p.b, (2 + k) * p.c⟩
  refine ⟨Trunc3, inferInstance, d, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · apply Trunc3.ext
      · rfl
      · rfl
      · change (2 + k) * 0 = 0; omega
    · intro p q
      apply Trunc3.ext
      · rfl
      · rfl
      · change (2 + k) * (p.c + q.c) = (2 + k) * p.c + (2 + k) * q.c
        exact Int.mul_add (2 + k) p.c q.c
    · intro p q
      apply Trunc3.ext
      · change (0 : Int) = p.a * 0 + q.a * 0 + k * (0 * 0)
        simp
      · change p.a * q.b + p.b * q.a =
          (p.a * q.b + p.b * 0) + (q.a * p.b + q.b * 0) + (k * (0 * q.b + p.b * 0) + 0 * (0 * 0))
        simp [Int.mul_comm]
      · change (2 + k) * (p.a * q.c + p.b * q.b + p.c * q.a) =
          (p.a * ((2 + k) * q.c) + p.b * q.b + p.c * 0) +
          (q.a * ((2 + k) * p.c) + q.b * p.b + q.c * 0) +
          (k * (0 * ((2 + k) * q.c) + p.b * q.b + ((2 + k) * p.c) * 0) +
           0 * (0 * q.b + p.b * 0) + 0 * (0 * 0))
        have h1 : p.a * ((2 + k) * q.c) = (2 + k) * (p.a * q.c) := by
          rw [← Int.mul_assoc, Int.mul_comm p.a (2 + k), Int.mul_assoc]
        have h2 : q.a * ((2 + k) * p.c) = (2 + k) * (p.c * q.a) := by
          rw [← Int.mul_assoc, Int.mul_comm q.a (2 + k), Int.mul_assoc, Int.mul_comm q.a p.c]
        have h3 : (2 + k) * (p.b * q.b) =
            p.b * q.b + q.b * p.b + k * (p.b * q.b) := by
          rw [Int.add_mul, Int.mul_comm q.b p.b]
          omega
        rw [Int.mul_add, Int.mul_add, h1, h2, h3]
        simp
        omega
  · intro h2d
    let x : Trunc3 := ⟨0, 1, 0⟩
    have hmul := h2d.2.2 x x
    have hc := congrArg Trunc3.c hmul
    change (2 + k) * (0 * 0 + 1 * 1 + 0 * 0) + (2 + k) * (0 * 0 + 1 * 1 + 0 * 0) =
      (0 * ((2 + k) * 0 + (2 + k) * 0) + 1 * (1 + 1) + 0 * (0 + 0)) +
      (0 * ((2 + k) * 0 + (2 + k) * 0) + 1 * (1 + 1) + 0 * (0 + 0)) +
      (k * ((0 + 0) * ((2 + k) * 0 + (2 + k) * 0) + (1 + 1) * (1 + 1) +
            ((2 + k) * 0 + (2 + k) * 0) * (0 + 0)) +
       0 * ((0 + 0) * (1 + 1) + (1 + 1) * (0 + 0)) + 0 * ((0 + 0) * (0 + 0))) at hc
    omega

/-! ### Main theorem assembly -/

private theorem proof_main : type_of% @OMA.S_mo_455743.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- Part 1a: Preimage characterization of square-zero-mod-k
    intro R A _ _ k f hf hsurj
    exact sqZeroMod_iff_preimage k f hf hsurj
  · -- Part 1b: Well-defined A-action on ker f mod k R
    intro R A _ _ k f hf hsq r₁ r₂ a hr ha
    exact sqZeroMod_action_mod k f hf hsq r₁ r₂ a hr ha
  · -- Part 1c: Non-nilpotent witness Z → Z/kZ for k ≥ 2
    intro k hk
    refine ⟨?_, ?_, by omega, ?_⟩
    · intro a b ha _
      refine ⟨(a / k) * b, ?_⟩
      have ha' : a = k * (a / k) := by
        have h := Int.mul_ediv_add_emod a k
        rw [ha, Int.add_zero] at h
        exact h.symm
      calc
        a * b = (k * (a / k)) * b := by rw [← ha']
        _ = k * ((a / k) * b) := Int.mul_assoc k (a / k) b
    · exact Int.emod_self
    · intro a _ haa
      exact (Int.mul_eq_zero.mp haa).elim id id
  · -- Part 2a: Commutative ring laws and square-zero-mod-k for R_k(A)
    intro A _ k
    refine ⟨sqModMul_assoc k, sqModMul_comm k, sqModMul_one_left k, sqModMul_distrib k, ?_, ?_⟩
    · intro p q; rfl
    · intro p q hp hq
      rcases p with ⟨a, b⟩
      rcases q with ⟨c, d⟩
      dsimp at hp hq
      subst hp; subst hq
      refine ⟨(0, b * d), ?_⟩
      dsimp [sqModMul]
      apply Prod.ext
      · dsimp
        rw [zero_mul, mul_zero]
      · dsimp
        rw [zero_mul, mul_zero, add_zero, zero_add, zero_mul, add_zero, zero_mul, mul_zero,
            add_zero]
  · -- Part 2b: Exact bijection between ring sections of R_k(A) → A and k-deformed derivations
    intro A _ k d
    constructor
    · intro ⟨h1, hadd, hmul⟩
      refine ⟨h1, ?_, ?_⟩
      · intro a b
        have h := congrArg Prod.snd (hadd a b)
        exact h
      · intro a b
        have h := congrArg Prod.snd (hmul a b)
        dsimp [sqModMul] at h
        rw [mul_comm (d a) b] at h
        exact h
    · intro ⟨h1, hadd, hmul⟩
      refine ⟨h1, ?_, ?_⟩
      · intro a b
        apply Prod.ext
        · rfl
        · exact hadd a b
      · intro a b
        apply Prod.ext
        · rfl
        · dsimp [sqModMul]
          rw [mul_comm (d a) b]
          exact hmul a b
  · -- Part 2c: k-deformed derivation induces endomorphism lifting id mod k
    intro A _ k d hd
    exact kDeriv_to_end k d hd
  · -- Part 2d: Torsion-free converse and uniqueness
    intro A _ k htf φ b hφ hb
    exact end_to_kDeriv k htf φ b hφ hb
  · -- Part 3a: k = 0 derivations form an A-module
    intro A _ d₁ d₂ c h1 h2
    exact kDeriv_zero_linear d₁ d₂ c h1 h2
  · -- Part 3b: k ≠ 0 breaks additive linearity
    intro k hk
    exact kDeriv_nonlinear_witness k hk

end Mo455743Proof

theorem OMA.solution : type_of% @OMA.S_mo_455743.main :=
  Mo455743Proof.proof_main
