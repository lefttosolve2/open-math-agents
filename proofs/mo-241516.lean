import OMAStatements.S_mo_241516

namespace OMA.P_mo_241516

open OMA.S_mo_241516

private lemma q_ne_zero_1 : (1 : ℚ) ≠ 0 := by intro h; cases h
private lemma q_ne_zero_2 : (2 : ℚ) ≠ 0 := by intro h; cases h
private lemma q_ne_zero_3 : (3 : ℚ) ≠ 0 := by intro h; cases h
private lemma q_ne_zero_6 : (6 : ℚ) ≠ 0 := by intro h; cases h

private lemma q_add_1_1 : (1 : ℚ) + 1 = 2 := by
  change ((1 : Int) : ℚ) + ((1 : Int) : ℚ) = ((2 : Int) : ℚ)
  rw [← Rat.intCast_add]; rfl

private lemma q_add_2_1 : (2 : ℚ) + 1 = 3 := by
  change ((2 : Int) : ℚ) + ((1 : Int) : ℚ) = ((3 : Int) : ℚ)
  rw [← Rat.intCast_add]; rfl

private lemma q_add_3_1 : (3 : ℚ) + 1 = 4 := by
  change ((3 : Int) : ℚ) + ((1 : Int) : ℚ) = ((4 : Int) : ℚ)
  rw [← Rat.intCast_add]; rfl

private lemma q_mul_2_2 : (2 : ℚ) * 2 = 4 := by
  change ((2 : Int) : ℚ) * ((2 : Int) : ℚ) = ((4 : Int) : ℚ)
  rw [← Rat.intCast_mul]; rfl

private lemma q_mul_2_3 : (2 : ℚ) * 3 = 6 := by
  change ((2 : Int) : ℚ) * ((3 : Int) : ℚ) = ((6 : Int) : ℚ)
  rw [← Rat.intCast_mul]; rfl

private lemma q_mul_2_4 : (2 : ℚ) * 4 = 8 := by
  change ((2 : Int) : ℚ) * ((4 : Int) : ℚ) = ((8 : Int) : ℚ)
  rw [← Rat.intCast_mul]; rfl

private lemma q_inv_2 : (2 : ℚ)⁻¹ = 1 / 2 := by
  rw [Rat.div_def, Rat.one_mul]

private lemma q_half_mul_2 : (1 / 2 : ℚ) * 2 = 1 := by
  rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel 2 q_ne_zero_2]

private lemma q_half_mul_4 : (1 / 2 : ℚ) * 4 = 2 := by
  rw [← q_mul_2_2, ← Rat.mul_assoc, q_half_mul_2, Rat.one_mul]

private lemma q_half_add_half : (1 / 2 : ℚ) + (1 / 2 : ℚ) = 1 := by
  rw [← Rat.one_mul (1 / 2 : ℚ), ← Rat.add_mul, q_add_1_1, Rat.mul_comm, q_half_mul_2]

private lemma q_sixth_mul_3 : (1 / 6 : ℚ) * 3 = 1 / 2 := by
  have h1 : ((1 / 6 : ℚ) * 3) * 2 = (1 / 2 : ℚ) * 2 := by
    rw [Rat.mul_assoc, Rat.mul_comm (3 : ℚ) 2, q_mul_2_3]
    rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel 6 q_ne_zero_6, q_half_mul_2]
  have h2 := congrArg (fun x => x * (2 : ℚ)⁻¹) h1
  rw [Rat.mul_assoc ((1 / 6 : ℚ) * 3), Rat.mul_assoc (1 / 2 : ℚ),
      Rat.mul_inv_cancel 2 q_ne_zero_2, Rat.mul_one, Rat.mul_one] at h2
  exact h2

private lemma q_sixth_mul_8 : (1 / 6 : ℚ) * 8 = 1 + (1 / 6 : ℚ) * 2 := by
  have h8 : (8 : ℚ) = 6 + 2 := by
    change ((8 : Int) : ℚ) = ((6 : Int) : ℚ) + ((2 : Int) : ℚ)
    rw [← Rat.intCast_add]; rfl
  rw [h8, Rat.mul_add, Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel 6 q_ne_zero_6]

private lemma q_two_sub_half : (2 : ℚ) + -(1 / 2 : ℚ) = 3 / 2 := by
  have h1 : ((2 : ℚ) + -(1 / 2 : ℚ)) * 2 = (3 / 2 : ℚ) * 2 := by
    rw [Rat.add_mul, Rat.neg_mul, q_mul_2_2, q_half_mul_2]
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel 2 q_ne_zero_2, Rat.mul_one]
    rw [← q_add_3_1, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
  have h2 := congrArg (fun x => x * (2 : ℚ)⁻¹) h1
  rw [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_inv_cancel 2 q_ne_zero_2, Rat.mul_one, Rat.mul_one] at h2
  exact h2

private lemma q_half_mul_neg3 : (1 / 2 : ℚ) * (-3 : ℚ) = -(3 / 2 : ℚ) := by
  rw [Rat.mul_neg, Rat.div_def, Rat.one_mul, Rat.mul_comm, ← Rat.div_def]

private lemma q_neg1_mul_neg1 : (-1 : ℚ) * -1 = 1 := by
  rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.one_mul]

private lemma rat_neg_one_mul (a : ℚ) : (-1 : ℚ) * a = -a := by
  rw [Rat.neg_mul, Rat.one_mul]

private lemma rat_sub_eq_self_iff (a b : ℚ) : a - b = a ↔ b = 0 := by
  constructor
  · intro h
    have h1 : -a + (a - b) = -a + a := congrArg (fun x => -a + x) h
    rw [Rat.sub_eq_add_neg, ← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add] at h1
    have h2 : -(-b) = -(0 : ℚ) := congrArg (fun x => -x) h1
    rw [Rat.neg_neg] at h2
    simpa using h2
  · intro h
    rw [h, Rat.sub_eq_add_neg]
    simp

private lemma rat_add_right_cancel_zero (a b : ℚ) : a + b = a → b = 0 := by
  intro h
  have h1 : -a + (a + b) = -a + a := congrArg (fun x => -a + x) h
  rw [← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add] at h1
  exact h1

private lemma rat_sub_one_add_eq_self_iff (a g : ℚ) : a - 1 + g = a ↔ g = 1 := by
  constructor
  · intro h
    have h1 : a + (-1 + g) = a := by
      rw [← Rat.add_assoc, ← Rat.sub_eq_add_neg]
      exact h
    have h2 : -1 + g = 0 := rat_add_right_cancel_zero a (-1 + g) h1
    have h3 : 1 + (-1 + g) = 1 + (0 : ℚ) := congrArg (fun x => 1 + x) h2
    rw [← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add, Rat.add_zero] at h3
    exact h3
  · intro h
    rw [h, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]

private lemma rat_neg_sub (a b : ℚ) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]

private lemma rat_add_zero2 {A1 A2 : Type} {Y : ThreefoldChow A1 A2}
    (hY : IsThreefoldChow Y) (x : A2) : Y.add2 x Y.zero2 = x := by
  rw [hY.2.2.2.2.2.2.2.2.2.2.2.2.1, hY.2.2.2.2.2.2.2.2.2.2.2.2.2.1]

private lemma mul11_zero_right {A1 A2 : Type} {Y : ThreefoldChow A1 A2}
    (hY : IsThreefoldChow Y) (x : A1) : Y.mul11 x Y.zero1 = Y.zero2 := by
  rw [hY.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  exact hY.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x

private lemma mul12_neg_left {A1 A2 : Type} {Y : ThreefoldChow A1 A2}
    (hY : IsThreefoldChow Y) (x : A1) (y : A2) : Y.mul12 (Y.neg1 x) y = -Y.mul12 x y := by
  rw [hY.2.2.2.2.2.2.2.2.2.2.1 x]
  rw [hY.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  exact rat_neg_one_mul (Y.mul12 x y)

private lemma mul12_neg_right {A1 A2 : Type} {Y : ThreefoldChow A1 A2}
    (hY : IsThreefoldChow Y) (x : A1) (y : A2) : Y.mul12 x (Y.neg2 y) = -Y.mul12 x y := by
  rw [hY.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 y]
  rw [hY.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  exact rat_neg_one_mul (Y.mul12 x y)

private lemma neg1_zero {A1 A2 : Type} {Y : ThreefoldChow A1 A2}
    (hY : IsThreefoldChow Y) : Y.neg1 Y.zero1 = Y.zero1 := by
  rw [hY.2.2.2.2.2.2.2.2.2.2.1]
  exact hY.2.2.2.2.2.2.2.2.2.1 (-1)

private lemma chiSheaf_curve {A1 A2 : Type} {Y : ThreefoldChow A1 A2}
    (hY : IsThreefoldChow Y) {N : ChernChar A1 A2} (hN : IsCurveSupported Y N) :
    chiSheaf Y N = (1 / 2) * Y.mul12 Y.c1Y N.ch2 + N.ch3 := by
  rcases hN with ⟨hN0, hN1⟩
  unfold chiSheaf chMul tdClass
  dsimp only
  rw [hN0, hN1]
  rw [Rat.zero_mul, Rat.zero_add, Rat.mul_one]
  rw [hY.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  rw [Rat.zero_add]
  rw [hY.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]

private lemma chiPair_curve {A1 A2 : Type} {Y : ThreefoldChow A1 A2}
    (hY : IsThreefoldChow Y) (M : ChernChar A1 A2) {N : ChernChar A1 A2}
    (hN : IsCurveSupported Y N) :
    chiPair Y M N = M.ch0 * chiSheaf Y N - Y.mul12 M.ch1 N.ch2 := by
  rw [chiSheaf_curve hY hN]
  rcases hN with ⟨hN0, hN1⟩
  unfold chiPair chiSheaf chMul chDual tdClass
  dsimp only
  rw [hN0, hN1]
  rw [Rat.mul_zero, Rat.zero_mul, Rat.zero_add, Rat.mul_one]
  have hsmul1z : Y.smul1 M.ch0 Y.zero1 = Y.zero1 := hY.2.2.2.2.2.2.2.2.2.1 M.ch0
  have hsmul10 : Y.smul1 0 (Y.neg1 M.ch1) = Y.zero1 := hY.2.2.2.2.2.2.2.2.1 (Y.neg1 M.ch1)
  have hadd1z : Y.add1 Y.zero1 Y.zero1 = Y.zero1 := hY.2.2.1 Y.zero1
  rw [hsmul1z, hsmul10, hadd1z]
  rw [hY.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  rw [Rat.zero_add]
  rw [mul11_zero_right hY]
  rw [hY.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  rw [rat_add_zero2 hY, rat_add_zero2 hY]
  rw [hY.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  rw [Rat.mul_zero, Rat.add_zero, Rat.add_zero]
  rw [hY.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  rw [hY.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  rw [mul12_neg_left hY]
  rw [Rat.mul_add, Rat.sub_eq_add_neg]
  have h1 : (1 / 2 : ℚ) * (M.ch0 * Y.mul12 Y.c1Y N.ch2) =
      M.ch0 * ((1 / 2 : ℚ) * Y.mul12 Y.c1Y N.ch2) := by
    rw [← Rat.mul_assoc, Rat.mul_comm (1 / 2 : ℚ) M.ch0, Rat.mul_assoc]
  rw [h1, ← Rat.add_assoc]

private lemma chNeg_curve {A1 A2 : Type} {Y : ThreefoldChow A1 A2}
    (hY : IsThreefoldChow Y) {N : ChernChar A1 A2} (hN : IsCurveSupported Y N) :
    IsCurveSupported Y (chNeg Y N) := by
  rcases hN with ⟨hN0, hN1⟩
  constructor
  · unfold chNeg; dsimp only; rw [hN0]; rfl
  · unfold chNeg; dsimp only; rw [hN1]; exact neg1_zero hY

private lemma chiSheaf_neg_curve {A1 A2 : Type} {Y : ThreefoldChow A1 A2}
    (hY : IsThreefoldChow Y) {N : ChernChar A1 A2} (hN : IsCurveSupported Y N) :
    chiSheaf Y (chNeg Y N) = -chiSheaf Y N := by
  have hneg := chNeg_curve hY hN
  rw [chiSheaf_curve hY hneg, chiSheaf_curve hY hN]
  unfold chNeg
  dsimp only
  rw [mul12_neg_right hY, Rat.mul_neg, Rat.neg_add]

private lemma chiPair_shift_curve {A1 A2 : Type} {Y : ThreefoldChow A1 A2}
    (hY : IsThreefoldChow Y) (M : ChernChar A1 A2) {N : ChernChar A1 A2}
    (hN : IsCurveSupported Y N) :
    chiPair Y M (chNeg Y N) = Y.mul12 M.ch1 N.ch2 - M.ch0 * chiSheaf Y N := by
  have hneg := chNeg_curve hY hN
  rw [chiPair_curve hY M hneg, chiSheaf_neg_curve hY hN]
  unfold chNeg
  dsimp only
  rw [mul12_neg_right hY, Rat.mul_neg, Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_comm,
      ← Rat.sub_eq_add_neg]

private lemma twist_curve {A1 A2 : Type} {Y : ThreefoldChow A1 A2}
    (hY : IsThreefoldChow Y) {N : ChernChar A1 A2} (hN : IsCurveSupported Y N) (L : A1) :
    IsCurveSupported Y (chMul Y N (chLineBundle Y L)) ∧
    (chMul Y N (chLineBundle Y L)).ch2 = N.ch2 ∧
    chiSheaf Y (chMul Y N (chLineBundle Y L)) = chiSheaf Y N + Y.mul12 L N.ch2 := by
  have hchiN := chiSheaf_curve hY hN
  rcases hN with ⟨hN0, hN1⟩
  have hsupp : IsCurveSupported Y (chMul Y N (chLineBundle Y L)) := by
    constructor
    · unfold chMul chLineBundle; dsimp only; rw [hN0, Rat.zero_mul]
    · unfold chMul chLineBundle; dsimp only; rw [hN0, hN1]
      rw [hY.2.2.2.2.2.2.2.2.1, hY.2.2.2.2.2.2.2.1, hY.2.2.1]
  have hch2 : (chMul Y N (chLineBundle Y L)).ch2 = N.ch2 := by
    unfold chMul chLineBundle; dsimp only; rw [hN0, hN1]
    rw [hY.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    rw [hY.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    rw [hY.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    rw [hY.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact hY.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 N.ch2
  refine ⟨hsupp, hch2, ?_⟩
  rw [chiSheaf_curve hY hsupp, hch2, hchiN]
  unfold chMul chLineBundle
  dsimp only
  rw [hN0, hN1]
  rw [Rat.zero_mul, Rat.zero_add, Rat.mul_one]
  rw [hY.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Rat.zero_add]
  rw [Rat.add_assoc, Rat.add_comm N.ch3 (Y.mul12 L N.ch2), ← Rat.add_assoc]

private lemma p3_is_threefold : IsThreefoldChow P3Chow := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z; exact Rat.add_assoc x y z
  · intro x y; exact Rat.add_comm x y
  · intro x; exact Rat.zero_add x
  · intro x; exact Rat.add_neg_cancel x
  · intro a x y; exact Rat.mul_add a x y
  · intro a b x; exact Rat.add_mul a b x
  · intro a b x; exact Rat.mul_assoc a b x
  · intro x; exact Rat.one_mul x
  · intro x; exact Rat.zero_mul x
  · intro a; exact Rat.mul_zero a
  · intro x; exact (rat_neg_one_mul x).symm
  · intro x y z; exact Rat.add_assoc x y z
  · intro x y; exact Rat.add_comm x y
  · intro x; exact Rat.zero_add x
  · intro x; exact Rat.add_neg_cancel x
  · intro a x y; exact Rat.mul_add a x y
  · intro a b x; exact Rat.add_mul a b x
  · intro a b x; exact Rat.mul_assoc a b x
  · intro x; exact Rat.one_mul x
  · intro x; exact Rat.zero_mul x
  · intro a; exact Rat.mul_zero a
  · intro x; exact (rat_neg_one_mul x).symm
  · intro x y; exact Rat.mul_comm x y
  · intro x y z; exact Rat.add_mul x y z
  · intro a x y; exact Rat.mul_assoc a x y
  · intro x; exact Rat.zero_mul x
  · intro x y z; exact Rat.add_mul x y z
  · intro x y z; exact Rat.mul_add x y z
  · intro a x y; exact Rat.mul_assoc a x y
  · intro a x y
    dsimp only [P3Chow]
    rw [← Rat.mul_assoc, Rat.mul_comm x a, Rat.mul_assoc]
  · intro y; exact Rat.zero_mul y
  · intro x; exact Rat.mul_zero x
  · intro x y z
    dsimp only [P3Chow]
    rw [← Rat.mul_assoc, Rat.mul_comm (x * y) z]

private lemma chP3Line_eq : chP3Line = ⟨0, 0, 1, -1⟩ := by
  unfold chP3Line chAdd chNeg chLineBundle P3Chow
  dsimp only
  congr 1
  · rw [Rat.neg_add, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add, Rat.neg_add_cancel]
  · rw [Rat.zero_add, Rat.neg_add, Rat.neg_neg, q_add_1_1, Rat.add_neg_cancel]
  · rw [Rat.mul_zero, Rat.mul_zero, Rat.zero_add, q_neg1_mul_neg1, Rat.mul_one, q_half_add_half]
    have hm2 : (-2 : ℚ) * -2 = 4 := by rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, q_mul_2_2]
    rw [hm2, q_half_mul_4]
    rw [← q_add_1_1, ← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add]
  · rw [Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, Rat.zero_add]
    rw [q_neg1_mul_neg1, Rat.mul_one, Rat.mul_neg, Rat.mul_one]
    rw [Rat.neg_add, Rat.neg_neg]
    have hm2c : (-2 : ℚ) * ((-2 : ℚ) * -2) = -8 := by
      have hm2 : (-2 : ℚ) * -2 = 4 := by rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, q_mul_2_2]
      rw [hm2, Rat.neg_mul, q_mul_2_4]
    rw [hm2c, Rat.mul_neg, q_sixth_mul_8, Rat.neg_add]
    have h2s : (1 / 6 : ℚ) + (1 / 6 : ℚ) = (1 / 6 : ℚ) * 2 := by
      conv => lhs; rw [← Rat.mul_one (1 / 6 : ℚ)]
      rw [← Rat.mul_add, q_add_1_1]
    rw [h2s, Rat.add_comm (-1 : ℚ) (-((1 / 6 : ℚ) * 2)), ← Rat.add_assoc, Rat.add_neg_cancel,
        Rat.zero_add]

private lemma chP3LineTwist_neg1_eq : chP3LineTwist (-1) = ⟨0, 0, 1, -2⟩ := by
  unfold chP3LineTwist
  rw [chP3Line_eq]
  unfold chMul chLineBundle P3Chow
  dsimp only
  congr 1
  · rw [Rat.zero_mul]
  · rw [Rat.zero_mul, Rat.mul_zero, Rat.zero_add]
  · rw [Rat.zero_mul, Rat.zero_mul, Rat.zero_add, Rat.zero_add, Rat.one_mul]
  · rw [Rat.zero_mul, Rat.zero_mul, Rat.zero_add, Rat.zero_add, Rat.mul_one]
    rw [← Rat.neg_add, q_add_1_1]

private lemma rat_half_sq_id (e : ℚ) :
    (0 : ℚ) + -((1 / 2 : ℚ) * (-1 * -1) + (1 / 2 : ℚ) * (-e * -e)) +
      (1 / 2 : ℚ) * ((-e - 1) * (-e - 1)) = e := by
  have h2 : (-e) * (-e) = e * e := by rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
  have h3 : (-e - 1) * (-e - 1) = e * e + (e + e) + 1 := by
    rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.mul_add, Rat.mul_add]
    rw [h2, q_neg1_mul_neg1, Rat.mul_neg, Rat.mul_one, Rat.neg_neg, Rat.neg_mul, Rat.one_mul,
        Rat.neg_neg, Rat.add_assoc, ← Rat.add_assoc e e 1, ← Rat.add_assoc]
  have hhalf : (1 / 2 : ℚ) * (e + e) = e := by
    rw [Rat.mul_add, ← Rat.add_mul, q_half_add_half, Rat.one_mul]
  rw [q_neg1_mul_neg1, h2, h3, Rat.zero_add, Rat.neg_add, Rat.mul_add, Rat.mul_add]
  rw [Rat.mul_one, hhalf]
  have h4 : -((1 / 2 : ℚ)) + -((1 / 2 : ℚ) * (e * e)) + ((1 / 2 : ℚ) * (e * e) + e + (1 / 2 : ℚ)) =
      (-((1 / 2 : ℚ)) + (1 / 2 : ℚ)) + (-((1 / 2 : ℚ) * (e * e)) + (1 / 2 : ℚ) * (e * e)) + e := by
    rw [Rat.add_assoc, Rat.add_assoc, Rat.add_assoc]
    rw [Rat.add_comm e (1 / 2 : ℚ)]
    rw [← Rat.add_assoc ((1 / 2 : ℚ) * (e * e)) (1 / 2 : ℚ) e]
    rw [Rat.add_comm ((1 / 2 : ℚ) * (e * e)) (1 / 2 : ℚ)]
    rw [← Rat.add_assoc (-((1 / 2 : ℚ) * (e * e)))]
    rw [← Rat.add_assoc (-((1 / 2 : ℚ) * (e * e)))]
    rw [Rat.add_comm (-((1 / 2 : ℚ) * (e * e))) (1 / 2 : ℚ)]
    rw [Rat.add_assoc (1 / 2 : ℚ), ← Rat.add_assoc (-((1 / 2 : ℚ))), Rat.add_assoc, Rat.add_assoc (1 / 2 : ℚ), ← Rat.add_assoc]
  rw [h4, Rat.neg_add_cancel, Rat.neg_add_cancel, Rat.zero_add, Rat.zero_add]

private lemma rat_cube_chi_id (e : ℚ) :
    (1 / 2 : ℚ) * (4 * e) +
      ((0 : ℚ) + -((1 / 6 : ℚ) * (-1 * (-1 * -1)) + (1 / 6 : ℚ) * (-e * (-e * -e))) +
        (1 / 6 : ℚ) * ((-e - 1) * ((-e - 1) * (-e - 1)))) =
      1 - (e - 1) * (e - 2) / 2 := by
  have h1 : (-1 : ℚ) * ((-1 : ℚ) * -1) = -1 := by
    rw [q_neg1_mul_neg1, Rat.mul_one]
  have h2 : (-e) * ((-e) * (-e)) = -(e * (e * e)) := by
    have hne : (-e) * (-e) = e * e := by rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    rw [hne, Rat.neg_mul]
  have hsq : (-e - 1) * (-e - 1) = e * e + (e + e) + 1 := by
    rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.mul_add, Rat.mul_add]
    have hne : (-e) * (-e) = e * e := by rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    rw [hne, q_neg1_mul_neg1, Rat.mul_neg, Rat.mul_one, Rat.neg_neg, Rat.neg_mul, Rat.one_mul,
        Rat.neg_neg, Rat.add_assoc, ← Rat.add_assoc e e 1, ← Rat.add_assoc]
  have hcub : (-e - 1) * ((-e - 1) * (-e - 1)) =
      -(e * (e * e)) + -(3 * (e * e)) + -(3 * e) + -1 := by
    rw [hsq, Rat.sub_eq_add_neg, Rat.add_mul]
    rw [Rat.neg_mul, Rat.neg_mul, Rat.one_mul]
    rw [Rat.mul_add, Rat.mul_add, Rat.mul_add, Rat.mul_one]
    rw [Rat.neg_add, Rat.neg_add, Rat.neg_add, Rat.neg_add]
    have h3sq : -(e * e + e * e) + -(e * e) = -(3 * (e * e)) := by
      rw [← Rat.neg_add]
      congr 1
      rw [← q_add_2_1, ← q_add_1_1, Rat.add_mul, Rat.add_mul, Rat.one_mul]
    have hstep1 :
        (-(e * (e * e)) + -(e * e + e * e) + -e) + (-(e * e) + -(e + e) + -1) =
        (-(e * (e * e)) + (-(e * e + e * e) + -(e * e))) + ((-(e + e) + -e) + -1) := by
      rw [Rat.add_assoc (-(e * (e * e)) + -(e * e + e * e))]
      rw [Rat.add_comm (-e) (-(e * e) + -(e + e) + -1)]
      rw [Rat.add_assoc (-(e * e)) (-(e + e)) (-1)]
      rw [Rat.add_assoc (-(e * e)) (-(e + e) + -1) (-e)]
      rw [← Rat.add_assoc (-(e * (e * e)) + -(e * e + e * e)) (-(e * e))]
      rw [Rat.add_assoc (-(e * (e * e))) (-(e * e + e * e)) (-(e * e))]
      rw [Rat.add_comm (-(e + e) + -1) (-e)]
      rw [← Rat.add_assoc (-e) (-(e + e)) (-1)]
      rw [Rat.add_comm (-e) (-(e + e))]
    rw [← @Rat.neg_add (e * e) (e * e), @Rat.neg_add (e * e) (e + e), hstep1, h3sq]
    have h3e2 : -(e + e) + -e = -(3 * e) := by
      rw [← Rat.neg_add]
      congr 1
      rw [← q_add_2_1, ← q_add_1_1, Rat.add_mul, Rat.add_mul, Rat.one_mul]
    rw [h3e2, ← Rat.add_assoc]
  have h2e : (1 / 2 : ℚ) * (4 * e) = 2 * e := by
    rw [← Rat.mul_assoc, q_half_mul_4]
  have hhalf3 : (1 / 6 : ℚ) * -(3 * (e * e)) = -(1 / 2 : ℚ) * (e * e) := by
    rw [Rat.mul_neg, ← Rat.mul_assoc, q_sixth_mul_3, Rat.neg_mul]
  have hhalf3e : (1 / 6 : ℚ) * -(3 * e) = -(1 / 2 : ℚ) * e := by
    rw [Rat.mul_neg, ← Rat.mul_assoc, q_sixth_mul_3, Rat.neg_mul]
  rw [h2e, h1, h2, hcub, Rat.zero_add, Rat.neg_add]
  rw [Rat.mul_neg, Rat.mul_neg, Rat.neg_neg, Rat.neg_neg]
  rw [Rat.mul_add, Rat.mul_add, Rat.mul_add]
  rw [hhalf3, hhalf3e, Rat.mul_neg, Rat.mul_neg]
  have hsimp :
      2 * e + (((1 / 6 : ℚ) * 1 + (1 / 6 : ℚ) * (e * (e * e))) +
        (-((1 / 6 : ℚ) * (e * (e * e))) + -(1 / 2 : ℚ) * (e * e) + -(1 / 2 : ℚ) * e +
          -((1 / 6 : ℚ) * 1))) =
      -(1 / 2 : ℚ) * (e * e) + (3 / 2 : ℚ) * e := by
    have hcancel :
        ((1 / 6 : ℚ) * 1 + (1 / 6 : ℚ) * (e * (e * e))) +
          (-((1 / 6 : ℚ) * (e * (e * e))) + -(1 / 2 : ℚ) * (e * e) + -(1 / 2 : ℚ) * e +
            -((1 / 6 : ℚ) * 1)) =
        -(1 / 2 : ℚ) * (e * e) + -(1 / 2 : ℚ) * e := by
      have ha : (1 / 6 : ℚ) * (e * (e * e)) + -((1 / 6 : ℚ) * (e * (e * e))) = 0 :=
        Rat.add_neg_cancel _
      have hb : (1 / 6 : ℚ) * 1 + -((1 / 6 : ℚ) * 1) = 0 := Rat.add_neg_cancel _
      rw [Rat.add_assoc ((1 / 6 : ℚ) * 1)]
      rw [Rat.add_assoc (-((1 / 6 : ℚ) * (e * (e * e)))),
          Rat.add_assoc (-((1 / 6 : ℚ) * (e * (e * e))))]
      rw [← Rat.add_assoc ((1 / 6 : ℚ) * (e * (e * e))) (-((1 / 6 : ℚ) * (e * (e * e))))]
      rw [ha, Rat.zero_add]
      rw [Rat.add_comm (-(1 / 2 : ℚ) * (e * e) + -(1 / 2 : ℚ) * e) (-((1 / 6 : ℚ) * 1))]
      rw [← Rat.add_assoc ((1 / 6 : ℚ) * 1) (-((1 / 6 : ℚ) * 1))]
      rw [hb, Rat.zero_add]
    rw [hcancel]
    rw [Rat.add_comm (-(1 / 2 : ℚ) * (e * e)) (-(1 / 2 : ℚ) * e)]
    rw [← Rat.add_assoc, ← Rat.add_mul, q_two_sub_half, Rat.add_comm]
  rw [hsimp]
  have hrhs : 1 - (e - 1) * (e - 2) / 2 = -(1 / 2 : ℚ) * (e * e) + (3 / 2 : ℚ) * e := by
    rw [Rat.div_def, q_inv_2, Rat.mul_comm ((e - 1) * (e - 2)) (1 / 2 : ℚ)]
    have hexp : (e - 1) * (e - 2) = e * e + (-3) * e + 2 := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_mul, Rat.mul_add, Rat.mul_add]
      rw [Rat.mul_neg, Rat.neg_mul, Rat.one_mul, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
      rw [Rat.one_mul, Rat.add_assoc (e * e), ← Rat.add_assoc (-(e * 2)) (-e) 2]
      have h3e : -(e * 2) + -e = (-3 : ℚ) * e := by
        rw [Rat.mul_comm e 2, ← Rat.neg_mul]
        have hm1 : -e = (-1 : ℚ) * e := (rat_neg_one_mul e).symm
        rw [hm1, ← Rat.add_mul, ← Rat.neg_add, q_add_2_1]
      rw [h3e, ← Rat.add_assoc]
    rw [hexp, Rat.mul_add, Rat.mul_add]
    have hc1 : (1 / 2 : ℚ) * ((-3 : ℚ) * e) = -(3 / 2 : ℚ) * e := by
      rw [← Rat.mul_assoc, q_half_mul_neg3]
    rw [hc1, q_half_mul_2, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_add]
    rw [Rat.neg_mul, Rat.neg_mul, Rat.neg_neg]
    rw [Rat.add_comm (-((1 / 2 : ℚ) * (e * e)) + (3 / 2 : ℚ) * e) (-1)]
    rw [← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
  exact hrhs.symm

private lemma chP3PlaneCurve_props (e : ℚ) :
    IsCurveSupported P3Chow (chP3PlaneCurve e) ∧
    (chP3PlaneCurve e).ch2 = e ∧
    chiSheaf P3Chow (chP3PlaneCurve e) = 1 - (e - 1) * (e - 2) / 2 := by
  have hsupp : IsCurveSupported P3Chow (chP3PlaneCurve e) := by
    constructor
    · unfold chP3PlaneCurve chAdd chNeg chLineBundle P3Chow; dsimp only
      rw [Rat.neg_add, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add, Rat.neg_add_cancel]
    · unfold chP3PlaneCurve chAdd chNeg chLineBundle P3Chow; dsimp only
      rw [Rat.zero_add, Rat.neg_add, Rat.neg_neg, Rat.neg_neg, Rat.sub_eq_add_neg]
      rw [Rat.add_assoc, Rat.add_comm e (-e + -1), Rat.add_assoc, Rat.add_comm (-1 : ℚ) e]
      rw [← Rat.add_assoc (-e) e (-1), Rat.neg_add_cancel, Rat.zero_add, Rat.add_neg_cancel]
  have hch2 : (chP3PlaneCurve e).ch2 = e := by
    unfold chP3PlaneCurve chAdd chNeg chLineBundle P3Chow; dsimp only
    rw [Rat.mul_zero, Rat.mul_zero]
    exact rat_half_sq_id e
  refine ⟨hsupp, hch2, ?_⟩
  rw [chiSheaf_curve p3_is_threefold hsupp, hch2]
  unfold chP3PlaneCurve chAdd chNeg chLineBundle P3Chow
  dsimp only
  rw [Rat.mul_zero, Rat.mul_zero, Rat.mul_zero]
  exact rat_cube_chi_id e

end OMA.P_mo_241516

open OMA.S_mo_241516 OMA.P_mo_241516 in
theorem OMA.solution : type_of% @OMA.S_mo_241516.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A1 A2 Y hY M N hN
    refine ⟨chiPair_curve hY M hN, chiPair_shift_curve hY M hN, ?_, ?_, ?_⟩
    · rw [chiPair_shift_curve hY M hN]
      exact rat_sub_eq_self_iff (Y.mul12 M.ch1 N.ch2) (M.ch0 * chiSheaf Y N)
    · intro L
      exact twist_curve hY hN L
    · rw [chiPair_curve hY (chLineBundle Y M.ch1) hN]
      rw [(twist_curve hY hN (Y.neg1 M.ch1)).2.2]
      unfold chLineBundle
      dsimp only
      rw [Rat.one_mul, mul12_neg_left hY, Rat.sub_eq_add_neg]
  · intro A1 A2 Y hY M N k g hN hchi
    refine ⟨?_, ?_, ?_⟩
    · rw [chiPair_shift_curve hY M hN, hchi]
    · intro hk
      have hval : chiPair Y (chLineBundle Y M.ch1) (chNeg Y N) = Y.mul12 M.ch1 N.ch2 - 1 + g := by
        rw [chiPair_shift_curve hY (chLineBundle Y M.ch1) hN, hchi, hk]
        unfold chLineBundle
        dsimp only
        rw [Rat.zero_add, Rat.one_mul, Rat.sub_eq_add_neg, rat_neg_sub]
        rw [Rat.sub_eq_add_neg, Rat.add_comm g (-1 : ℚ), ← Rat.add_assoc, ← Rat.sub_eq_add_neg]
      refine ⟨hval, ?_⟩
      rw [hval]
      exact rat_sub_one_add_eq_self_iff (Y.mul12 M.ch1 N.ch2) g
    · intro hg hk
      have h0 : chiSheaf Y N = 0 := by
        rw [hchi, hg, hk, Rat.neg_add_cancel, Rat.sub_eq_add_neg]
        simp
      refine ⟨h0, ?_⟩
      rw [chiPair_shift_curve hY (chLineBundle Y M.ch1) hN, h0]
      unfold chLineBundle
      dsimp only
      rw [Rat.mul_zero, Rat.sub_eq_add_neg]
      simp
  · have hLsupp : IsCurveSupported P3Chow chP3Line := by
      rw [chP3Line_eq]; exact ⟨rfl, rfl⟩
    have hLch2 : chP3Line.ch2 = 1 := by
      rw [chP3Line_eq]
    have hLchi : chiSheaf P3Chow chP3Line = 1 := by
      rw [chiSheaf_curve p3_is_threefold hLsupp, chP3Line_eq]
      unfold P3Chow; dsimp only
      rw [Rat.mul_one, q_half_mul_4, ← q_add_1_1, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
    have hTsupp : IsCurveSupported P3Chow (chP3LineTwist (-1)) := by
      rw [chP3LineTwist_neg1_eq]; exact ⟨rfl, rfl⟩
    have hTch2 : (chP3LineTwist (-1)).ch2 = 1 := by
      rw [chP3LineTwist_neg1_eq]
    have hTchi : chiSheaf P3Chow (chP3LineTwist (-1)) = 0 := by
      rw [chiSheaf_curve p3_is_threefold hTsupp, chP3LineTwist_neg1_eq]
      unfold P3Chow; dsimp only
      rw [Rat.mul_one, q_half_mul_4, Rat.add_neg_cancel]
    refine ⟨p3_is_threefold, hLsupp, hLch2, hLchi, ?_, hTsupp, hTch2, hTchi, ?_,
            chP3PlaneCurve_props, ?_⟩
    · intro d
      have hval : chiPair P3Chow (chLineBundle P3Chow d) (chNeg P3Chow chP3Line) = d - 1 := by
        rw [chiPair_shift_curve p3_is_threefold (chLineBundle P3Chow d) hLsupp, hLch2, hLchi]
        unfold chLineBundle P3Chow; dsimp only
        rw [Rat.mul_one, Rat.mul_one]
      refine ⟨hval, ?_⟩
      rw [hval]
      intro hEq
      exact q_ne_zero_1 ((rat_sub_eq_self_iff d 1).mp hEq)
    · intro d
      rw [chiPair_shift_curve p3_is_threefold (chLineBundle P3Chow d) hTsupp, hTch2, hTchi]
      unfold chLineBundle P3Chow; dsimp only
      rw [Rat.mul_one, Rat.mul_zero, Rat.sub_eq_add_neg]
      simp
    · intro d
      have h3 := chP3PlaneCurve_props 3
      have h4 := chP3PlaneCurve_props 4
      have h3chi : chiSheaf P3Chow (chP3PlaneCurve 3) = 0 := by
        rw [h3.2.2]
        have h31 : (3 : ℚ) - 1 = 2 := by
          rw [← q_add_2_1, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
        have h32 : (3 : ℚ) - 2 = 1 := by
          rw [← q_add_2_1, Rat.sub_eq_add_neg, Rat.add_comm (2 : ℚ) 1, Rat.add_assoc,
              Rat.add_neg_cancel, Rat.add_zero]
        rw [h31, h32, Rat.mul_one, Rat.div_def, Rat.mul_inv_cancel 2 q_ne_zero_2,
            Rat.sub_eq_add_neg, Rat.add_neg_cancel]
      have h4chi : chiSheaf P3Chow (chP3PlaneCurve 4) = -2 := by
        rw [h4.2.2]
        have h41 : (4 : ℚ) - 1 = 3 := by
          rw [← q_add_3_1, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
        have h42 : (4 : ℚ) - 2 = 2 := by
          rw [← q_add_3_1, ← q_add_2_1, Rat.add_assoc, q_add_1_1, Rat.sub_eq_add_neg,
              Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
        rw [h41, h42, Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel 2 q_ne_zero_2, Rat.mul_one]
        rw [← q_add_2_1, Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_comm (-2 : ℚ) (-1 : ℚ),
            ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
      have hv3 : chiPair P3Chow (chLineBundle P3Chow d) (chNeg P3Chow (chP3PlaneCurve 3)) = 3 * d := by
        rw [chiPair_shift_curve p3_is_threefold (chLineBundle P3Chow d) h3.1, h3.2.1, h3chi]
        unfold chLineBundle P3Chow; dsimp only
        rw [Rat.mul_comm d 3, Rat.mul_zero, Rat.sub_eq_add_neg]
        simp
      have hv4 : chiPair P3Chow (chLineBundle P3Chow d) (chNeg P3Chow (chP3PlaneCurve 4)) = 4 * d + 2 := by
        rw [chiPair_shift_curve p3_is_threefold (chLineBundle P3Chow d) h4.1, h4.2.1, h4chi]
        unfold chLineBundle P3Chow; dsimp only
        rw [Rat.mul_comm d 4, Rat.one_mul, Rat.sub_eq_add_neg, Rat.neg_neg]
      refine ⟨hv3, hv4, ?_⟩
      rw [hv4]
      intro hEq
      exact q_ne_zero_2 (rat_add_right_cancel_zero (4 * d) 2 hEq)
