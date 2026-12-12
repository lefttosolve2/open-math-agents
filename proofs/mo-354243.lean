import OMAStatements.S_mo_354243

namespace OMA.P_mo_354243

open OMA.S_mo_354243

/-! ### Part 1: Chow ring `A*(Gr(2, 5))` -/

private theorem Gr25Chow.ext {x y : Gr25Chow}
    (h00 : x.s00 = y.s00) (h10 : x.s10 = y.s10) (h20 : x.s20 = y.s20)
    (h11 : x.s11 = y.s11) (h30 : x.s30 = y.s30) (h21 : x.s21 = y.s21)
    (h31 : x.s31 = y.s31) (h22 : x.s22 = y.s22) (h32 : x.s32 = y.s32)
    (h33 : x.s33 = y.s33) : x = y := by
  cases x
  cases y
  cases h00; cases h10; cases h20; cases h11; cases h30
  cases h21; cases h31; cases h22; cases h32; cases h33
  rfl

private theorem Gr25Chow.add_assoc (x y z : Gr25Chow) :
    Gr25Chow.add (Gr25Chow.add x y) z = Gr25Chow.add x (Gr25Chow.add y z) := by
  cases x; cases y; cases z
  apply Gr25Chow.ext <;> dsimp [Gr25Chow.add] <;> omega

private theorem Gr25Chow.add_comm (x y : Gr25Chow) :
    Gr25Chow.add x y = Gr25Chow.add y x := by
  cases x; cases y
  apply Gr25Chow.ext <;> dsimp [Gr25Chow.add] <;> omega

private theorem Gr25Chow.add_zero (x : Gr25Chow) :
    Gr25Chow.add x Gr25Chow.zero = x := by
  cases x
  apply Gr25Chow.ext <;> dsimp [Gr25Chow.add, Gr25Chow.zero] <;> omega

private theorem Gr25Chow.add_neg (x : Gr25Chow) :
    Gr25Chow.add x (Gr25Chow.neg x) = Gr25Chow.zero := by
  cases x
  apply Gr25Chow.ext <;> dsimp [Gr25Chow.add, Gr25Chow.neg, Gr25Chow.zero] <;> omega

private theorem Gr25Chow.smul_add (k : Int) (x y : Gr25Chow) :
    Gr25Chow.smul k (Gr25Chow.add x y) =
      Gr25Chow.add (Gr25Chow.smul k x) (Gr25Chow.smul k y) := by
  cases x; cases y
  apply Gr25Chow.ext <;> dsimp [Gr25Chow.smul, Gr25Chow.add] <;> exact Int.mul_add k _ _

private theorem Gr25Chow.add_smul (a b : Int) (x : Gr25Chow) :
    Gr25Chow.smul (a + b) x =
      Gr25Chow.add (Gr25Chow.smul a x) (Gr25Chow.smul b x) := by
  cases x
  apply Gr25Chow.ext <;> dsimp [Gr25Chow.smul, Gr25Chow.add] <;> exact Int.add_mul a b _

private theorem Gr25Chow.smul_smul (a b : Int) (x : Gr25Chow) :
    Gr25Chow.smul a (Gr25Chow.smul b x) = Gr25Chow.smul (a * b) x := by
  cases x
  apply Gr25Chow.ext <;> dsimp [Gr25Chow.smul] <;> exact (Int.mul_assoc a b _).symm

private theorem Gr25Chow.smul_neg (k : Int) (x : Gr25Chow) :
    Gr25Chow.smul k (Gr25Chow.neg x) = Gr25Chow.neg (Gr25Chow.smul k x) := by
  cases x
  apply Gr25Chow.ext <;> dsimp [Gr25Chow.smul, Gr25Chow.neg] <;> exact Int.mul_neg k _

private theorem Gr25Chow.neg_eq_smul_neg_one (x : Gr25Chow) :
    Gr25Chow.neg x = Gr25Chow.smul (-1) x := by
  cases x
  apply Gr25Chow.ext <;> dsimp [Gr25Chow.neg, Gr25Chow.smul] <;> omega

private theorem Gr25Chow.smul_sub (k : Int) (x y : Gr25Chow) :
    Gr25Chow.smul k (Gr25Chow.sub x y) =
      Gr25Chow.sub (Gr25Chow.smul k x) (Gr25Chow.smul k y) := by
  rw [Gr25Chow.sub, Gr25Chow.sub, Gr25Chow.smul_add, Gr25Chow.smul_neg]

private theorem Gr25Chow.add_add_add_comm (a b c d : Gr25Chow) :
    Gr25Chow.add (Gr25Chow.add a b) (Gr25Chow.add c d) =
      Gr25Chow.add (Gr25Chow.add a c) (Gr25Chow.add b d) := by
  cases a; cases b; cases c; cases d
  apply Gr25Chow.ext <;> dsimp [Gr25Chow.add] <;> omega

private theorem Gr25Chow.sub_add_sub (a b c d : Gr25Chow) :
    Gr25Chow.sub (Gr25Chow.add a b) (Gr25Chow.add c d) =
      Gr25Chow.add (Gr25Chow.sub a c) (Gr25Chow.sub b d) := by
  cases a; cases b; cases c; cases d
  apply Gr25Chow.ext <;> dsimp [Gr25Chow.sub, Gr25Chow.add, Gr25Chow.neg] <;> omega

private theorem Gr25Chow.add_zip {a1 a2 b1 b2 c1 c2 : Gr25Chow}
    (h1 : a1 = Gr25Chow.add b1 c1) (h2 : a2 = Gr25Chow.add b2 c2) :
    Gr25Chow.add a1 a2 = Gr25Chow.add (Gr25Chow.add b1 b2) (Gr25Chow.add c1 c2) := by
  rw [h1, h2]
  exact Gr25Chow.add_add_add_comm b1 c1 b2 c2

private theorem Gr25Chow.mulC1_add (x y : Gr25Chow) :
    (Gr25Chow.add x y).mulC1 = Gr25Chow.add x.mulC1 y.mulC1 := by
  cases x; cases y
  apply Gr25Chow.ext <;> dsimp [Gr25Chow.mulC1, Gr25Chow.add] <;> omega

private theorem Gr25Chow.mulC2_add (x y : Gr25Chow) :
    (Gr25Chow.add x y).mulC2 = Gr25Chow.add x.mulC2 y.mulC2 := by
  cases x; cases y
  rfl

private theorem Gr25Chow.mulC1_neg (x : Gr25Chow) :
    (Gr25Chow.neg x).mulC1 = Gr25Chow.neg x.mulC1 := by
  cases x
  apply Gr25Chow.ext <;> dsimp [Gr25Chow.mulC1, Gr25Chow.neg] <;> omega

private theorem Gr25Chow.mulC2_neg (x : Gr25Chow) :
    (Gr25Chow.neg x).mulC2 = Gr25Chow.neg x.mulC2 := by
  cases x
  rfl

private theorem Gr25Chow.mulC1_sub (x y : Gr25Chow) :
    (Gr25Chow.sub x y).mulC1 = Gr25Chow.sub x.mulC1 y.mulC1 := by
  rw [Gr25Chow.sub, Gr25Chow.sub, Gr25Chow.mulC1_add, Gr25Chow.mulC1_neg]

private theorem Gr25Chow.mulC2_sub (x y : Gr25Chow) :
    (Gr25Chow.sub x y).mulC2 = Gr25Chow.sub x.mulC2 y.mulC2 := by
  rw [Gr25Chow.sub, Gr25Chow.sub, Gr25Chow.mulC2_add, Gr25Chow.mulC2_neg]

private theorem Gr25Chow.mulC1_smul (k : Int) (x : Gr25Chow) :
    (Gr25Chow.smul k x).mulC1 = Gr25Chow.smul k x.mulC1 := by
  cases x
  apply Gr25Chow.ext <;> dsimp [Gr25Chow.mulC1, Gr25Chow.smul] <;>
    simp only [Int.mul_zero, Int.mul_add]

private theorem Gr25Chow.mulC2_smul (k : Int) (x : Gr25Chow) :
    (Gr25Chow.smul k x).mulC2 = Gr25Chow.smul k x.mulC2 := by
  cases x
  apply Gr25Chow.ext <;> dsimp [Gr25Chow.mulC2, Gr25Chow.smul] <;>
    simp only [Int.mul_zero]

private theorem Gr25Chow.mulC1_mulC2 (x : Gr25Chow) :
    x.mulC2.mulC1 = x.mulC1.mulC2 := by
  cases x
  apply Gr25Chow.ext <;> dsimp [Gr25Chow.mulC1, Gr25Chow.mulC2] <;> omega

private theorem Gr25Chow.mul_add_right (x y z : Gr25Chow) :
    Gr25Chow.mul x (Gr25Chow.add y z) =
      Gr25Chow.add (Gr25Chow.mul x y) (Gr25Chow.mul x z) := by
  change Gr25Chow.mul x ⟨y.s00 + z.s00, y.s10 + z.s10, y.s20 + z.s20, y.s11 + z.s11,
    y.s30 + z.s30, y.s21 + z.s21, y.s31 + z.s31, y.s22 + z.s22, y.s32 + z.s32,
    y.s33 + z.s33⟩ = _
  unfold Gr25Chow.mul
  dsimp only
  apply Gr25Chow.add_zip
  · apply Gr25Chow.add_zip
    · apply Gr25Chow.add_zip
      · apply Gr25Chow.add_zip <;> exact Gr25Chow.add_smul _ _ _
      · apply Gr25Chow.add_zip <;> exact Gr25Chow.add_smul _ _ _
    · apply Gr25Chow.add_zip <;> exact Gr25Chow.add_smul _ _ _
  · apply Gr25Chow.add_zip
    · apply Gr25Chow.add_zip <;> exact Gr25Chow.add_smul _ _ _
    · apply Gr25Chow.add_zip <;> exact Gr25Chow.add_smul _ _ _

private theorem Gr25Chow.mul_add_left (x y z : Gr25Chow) :
    Gr25Chow.mul (Gr25Chow.add x y) z =
      Gr25Chow.add (Gr25Chow.mul x z) (Gr25Chow.mul y z) := by
  unfold Gr25Chow.mul
  simp only [Gr25Chow.mulC1_add, Gr25Chow.mulC2_add, Gr25Chow.sub_add_sub, Gr25Chow.smul_add]
  apply Gr25Chow.add_zip
  · apply Gr25Chow.add_zip
    · apply Gr25Chow.add_zip
      · apply Gr25Chow.add_zip <;> rfl
      · apply Gr25Chow.add_zip <;> rfl
    · apply Gr25Chow.add_zip <;> rfl
  · apply Gr25Chow.add_zip
    · apply Gr25Chow.add_zip <;> rfl
    · apply Gr25Chow.add_zip <;> rfl

private theorem Gr25Chow.mul_smul_left (k : Int) (x y : Gr25Chow) :
    Gr25Chow.mul (Gr25Chow.smul k x) y = Gr25Chow.smul k (Gr25Chow.mul x y) := by
  unfold Gr25Chow.mul
  simp only [Gr25Chow.mulC1_smul, Gr25Chow.mulC2_smul, Gr25Chow.smul_sub,
    Gr25Chow.smul_add, Gr25Chow.smul_smul, Int.mul_comm k, Int.mul_assoc]

private theorem Gr25Chow.mul_neg_left (x y : Gr25Chow) :
    Gr25Chow.mul (Gr25Chow.neg x) y = Gr25Chow.neg (Gr25Chow.mul x y) := by
  rw [Gr25Chow.neg_eq_smul_neg_one x, Gr25Chow.neg_eq_smul_neg_one (Gr25Chow.mul x y),
    Gr25Chow.mul_smul_left]

private theorem Gr25Chow.mul_sub_left (x y z : Gr25Chow) :
    Gr25Chow.mul (Gr25Chow.sub x y) z =
      Gr25Chow.sub (Gr25Chow.mul x z) (Gr25Chow.mul y z) := by
  rw [Gr25Chow.sub, Gr25Chow.sub, Gr25Chow.mul_add_left, Gr25Chow.mul_neg_left]

private theorem Gr25Chow.mul_mulC1_left (x y : Gr25Chow) :
    Gr25Chow.mul x.mulC1 y = (Gr25Chow.mul x y).mulC1 := by
  unfold Gr25Chow.mul
  simp only [Gr25Chow.mulC1_add, Gr25Chow.mulC1_sub, Gr25Chow.mulC1_smul,
    Gr25Chow.mulC1_mulC2]

private theorem Gr25Chow.mul_mulC2_left (x y : Gr25Chow) :
    Gr25Chow.mul x.mulC2 y = (Gr25Chow.mul x y).mulC2 := by
  unfold Gr25Chow.mul
  simp only [Gr25Chow.mulC2_add, Gr25Chow.mulC2_sub, Gr25Chow.mulC2_smul,
    ← Gr25Chow.mulC1_mulC2]

private theorem Gr25Chow.mul_one (x : Gr25Chow) :
    Gr25Chow.mul x Gr25Chow.one = x := by
  cases x
  apply Gr25Chow.ext <;> dsimp [Gr25Chow.mul, Gr25Chow.one, Gr25Chow.mulC1,
    Gr25Chow.mulC2, Gr25Chow.smul, Gr25Chow.add, Gr25Chow.sub, Gr25Chow.neg] <;> omega

private theorem Gr25Chow.one_mul (y : Gr25Chow) :
    Gr25Chow.mul Gr25Chow.one y = y := by
  cases y
  apply Gr25Chow.ext <;> dsimp [Gr25Chow.mul, Gr25Chow.one, Gr25Chow.mulC1,
    Gr25Chow.mulC2, Gr25Chow.smul, Gr25Chow.add, Gr25Chow.sub, Gr25Chow.neg] <;> omega

private theorem Gr25Chow.mul_comm (x y : Gr25Chow) :
    Gr25Chow.mul x y = Gr25Chow.mul y x := by
  have h : Gr25Chow.mul (Gr25Chow.mul Gr25Chow.one x) y = Gr25Chow.mul y x := by
    conv =>
      lhs
      arg 1
      unfold Gr25Chow.mul
    simp only [Gr25Chow.mul_add_left, Gr25Chow.mul_sub_left, Gr25Chow.mul_smul_left,
      Gr25Chow.mul_mulC1_left, Gr25Chow.mul_mulC2_left, Gr25Chow.one_mul]
    rfl
  rwa [Gr25Chow.one_mul] at h

private theorem Gr25Chow.mul_smul_right (k : Int) (x y : Gr25Chow) :
    Gr25Chow.mul x (Gr25Chow.smul k y) = Gr25Chow.smul k (Gr25Chow.mul x y) := by
  rw [Gr25Chow.mul_comm, Gr25Chow.mul_smul_left, Gr25Chow.mul_comm]

private theorem Gr25Chow.mul_sub_right (x y z : Gr25Chow) :
    Gr25Chow.mul x (Gr25Chow.sub y z) =
      Gr25Chow.sub (Gr25Chow.mul x y) (Gr25Chow.mul x z) := by
  rw [Gr25Chow.mul_comm, Gr25Chow.mul_sub_left, Gr25Chow.mul_comm, Gr25Chow.mul_comm z x]

private theorem Gr25Chow.mul_mulC1_right (x y : Gr25Chow) :
    Gr25Chow.mul x y.mulC1 = (Gr25Chow.mul x y).mulC1 := by
  rw [Gr25Chow.mul_comm, Gr25Chow.mul_mulC1_left, Gr25Chow.mul_comm]

private theorem Gr25Chow.mul_mulC2_right (x y : Gr25Chow) :
    Gr25Chow.mul x y.mulC2 = (Gr25Chow.mul x y).mulC2 := by
  rw [Gr25Chow.mul_comm, Gr25Chow.mul_mulC2_left, Gr25Chow.mul_comm]

private theorem Gr25Chow.mul_assoc (x y z : Gr25Chow) :
    Gr25Chow.mul (Gr25Chow.mul x y) z = Gr25Chow.mul x (Gr25Chow.mul y z) := by
  symm
  conv =>
    lhs
    arg 2
    unfold Gr25Chow.mul
  simp only [Gr25Chow.mul_add_right, Gr25Chow.mul_sub_right, Gr25Chow.mul_smul_right,
    Gr25Chow.mul_mulC1_right, Gr25Chow.mul_mulC2_right]
  rfl

private theorem splitting_identity (a b : Int) :
    (4 * a) * (3 * a + b) * (2 * a + 2 * b) * (a + 3 * b) * (4 * b) =
      (16 * (a * b)) * (2 * (a + b)) * (3 * ((a + b) * (a + b)) + 4 * (a * b)) := by
  have h1 : (3 * a + b) * (a + 3 * b) = 3 * ((a + b) * (a + b)) + 4 * (a * b) := by
    simp only [Int.add_mul, Int.mul_add]
    have hab : b * a = a * b := Int.mul_comm b a
    have h3a : 3 * a * a = 3 * (a * a) := Int.mul_assoc 3 a a
    have h3b : 3 * a * (3 * b) = 9 * (a * b) := by
      rw [Int.mul_assoc, ← Int.mul_assoc a 3 b, Int.mul_comm a 3, Int.mul_assoc 3 a b,
        ← Int.mul_assoc 3 3 (a * b)]
      rfl
    have hb3b : b * (3 * b) = 3 * (b * b) := by
      rw [← Int.mul_assoc, Int.mul_comm b 3, Int.mul_assoc]
    omega
  have h2 : 2 * a + 2 * b = 2 * (a + b) := (Int.mul_add 2 a b).symm
  have h3 : (4 * a) * (4 * b) = 16 * (a * b) := by
    rw [Int.mul_assoc, ← Int.mul_assoc a 4 b, Int.mul_comm a 4, Int.mul_assoc 4 a b,
      ← Int.mul_assoc 4 4 (a * b)]
    rfl
  calc
    (4 * a) * (3 * a + b) * (2 * a + 2 * b) * (a + 3 * b) * (4 * b)
        = ((4 * a) * (4 * b)) * (2 * a + 2 * b) * ((3 * a + b) * (a + 3 * b)) := by
          simp only [Int.mul_assoc]
          rw [Int.mul_comm (a + 3 * b) (4 * b)]
          rw [← Int.mul_assoc (2 * a + 2 * b) (4 * b) (a + 3 * b),
            Int.mul_comm (2 * a + 2 * b) (4 * b), Int.mul_assoc]
          rw [← Int.mul_assoc (3 * a + b) (4 * b) ((2 * a + 2 * b) * (a + 3 * b)),
            Int.mul_comm (3 * a + b) (4 * b), Int.mul_assoc]
          rw [← Int.mul_assoc (3 * a + b) (2 * a + 2 * b) (a + 3 * b),
            Int.mul_comm (3 * a + b) (2 * a + 2 * b), Int.mul_assoc, Int.mul_assoc]
    _ = (16 * (a * b)) * (2 * (a + b)) * (3 * ((a + b) * (a + b)) + 4 * (a * b)) := by
          rw [h3, h2, h1]

/-! ### Part 2: Chow ring `A*(Σ̃_L)` and Fulton's excess intersection formula -/

private theorem IncidenceChow.ext {a b : IncidenceChow}
    (h0 : a.c0 = b.c0) (h1 : a.h1 = b.h1) (h2 : a.x1 = b.x1) (h3 : a.hx1 = b.hx1)
    (h4 : a.x2 = b.x2) (h5 : a.hx2 = b.hx2) (h6 : a.x3 = b.x3) (h7 : a.hx3 = b.hx3) :
    a = b := by
  cases a; cases b
  cases h0; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; cases h7
  rfl

private theorem IncidenceChow.add_assoc (a b c : IncidenceChow) :
    IncidenceChow.add (IncidenceChow.add a b) c =
      IncidenceChow.add a (IncidenceChow.add b c) := by
  cases a; cases b; cases c
  apply IncidenceChow.ext <;> dsimp [IncidenceChow.add] <;> omega

private theorem IncidenceChow.add_comm (a b : IncidenceChow) :
    IncidenceChow.add a b = IncidenceChow.add b a := by
  cases a; cases b
  apply IncidenceChow.ext <;> dsimp [IncidenceChow.add] <;> omega

private theorem IncidenceChow.add_zero (a : IncidenceChow) :
    IncidenceChow.add a IncidenceChow.zero = a := by
  cases a
  apply IncidenceChow.ext <;> dsimp [IncidenceChow.add, IncidenceChow.zero] <;> omega

private theorem IncidenceChow.add_neg (a : IncidenceChow) :
    IncidenceChow.add a (IncidenceChow.neg a) = IncidenceChow.zero := by
  cases a
  apply IncidenceChow.ext <;> dsimp [IncidenceChow.add, IncidenceChow.neg, IncidenceChow.zero] <;>
    omega

private theorem IncidenceChow.smul_add (k : Int) (a b : IncidenceChow) :
    IncidenceChow.smul k (IncidenceChow.add a b) =
      IncidenceChow.add (IncidenceChow.smul k a) (IncidenceChow.smul k b) := by
  cases a; cases b
  apply IncidenceChow.ext <;> dsimp [IncidenceChow.smul, IncidenceChow.add] <;>
    exact Int.mul_add k _ _

private theorem IncidenceChow.add_smul (k1 k2 : Int) (a : IncidenceChow) :
    IncidenceChow.smul (k1 + k2) a =
      IncidenceChow.add (IncidenceChow.smul k1 a) (IncidenceChow.smul k2 a) := by
  cases a
  apply IncidenceChow.ext <;> dsimp [IncidenceChow.smul, IncidenceChow.add] <;>
    exact Int.add_mul k1 k2 _

private theorem IncidenceChow.smul_smul (k1 k2 : Int) (a : IncidenceChow) :
    IncidenceChow.smul k1 (IncidenceChow.smul k2 a) = IncidenceChow.smul (k1 * k2) a := by
  cases a
  apply IncidenceChow.ext <;> dsimp [IncidenceChow.smul] <;> exact (Int.mul_assoc k1 k2 _).symm

private theorem IncidenceChow.add_add_add_comm (a b c d : IncidenceChow) :
    IncidenceChow.add (IncidenceChow.add a b) (IncidenceChow.add c d) =
      IncidenceChow.add (IncidenceChow.add a c) (IncidenceChow.add b d) := by
  cases a; cases b; cases c; cases d
  apply IncidenceChow.ext <;> dsimp [IncidenceChow.add] <;> omega

private theorem IncidenceChow.add_zip {a1 a2 b1 b2 c1 c2 : IncidenceChow}
    (h1 : a1 = IncidenceChow.add b1 c1) (h2 : a2 = IncidenceChow.add b2 c2) :
    IncidenceChow.add a1 a2 = IncidenceChow.add (IncidenceChow.add b1 b2) (IncidenceChow.add c1 c2) := by
  rw [h1, h2]
  exact IncidenceChow.add_add_add_comm b1 c1 b2 c2

private theorem IncidenceChow.mulH_add (a b : IncidenceChow) :
    (IncidenceChow.add a b).mulH = IncidenceChow.add a.mulH b.mulH := by
  cases a; cases b
  rfl

private theorem IncidenceChow.mulXi_add (a b : IncidenceChow) :
    (IncidenceChow.add a b).mulXi = IncidenceChow.add a.mulXi b.mulXi := by
  cases a; cases b
  apply IncidenceChow.ext <;> dsimp [IncidenceChow.mulXi, IncidenceChow.add] <;> omega

private theorem IncidenceChow.mulH_smul (k : Int) (a : IncidenceChow) :
    (IncidenceChow.smul k a).mulH = IncidenceChow.smul k a.mulH := by
  cases a
  apply IncidenceChow.ext <;> dsimp [IncidenceChow.mulH, IncidenceChow.smul] <;>
    simp only [Int.mul_zero]

private theorem IncidenceChow.mulXi_smul (k : Int) (a : IncidenceChow) :
    (IncidenceChow.smul k a).mulXi = IncidenceChow.smul k a.mulXi := by
  cases a
  apply IncidenceChow.ext <;> dsimp [IncidenceChow.mulXi, IncidenceChow.smul] <;>
    simp only [Int.mul_zero, Int.mul_sub]

private theorem IncidenceChow.mulH_mulXi (a : IncidenceChow) :
    a.mulXi.mulH = a.mulH.mulXi := by
  cases a
  apply IncidenceChow.ext <;> dsimp [IncidenceChow.mulH, IncidenceChow.mulXi] <;> omega

private theorem IncidenceChow.mul_add_right (a b c : IncidenceChow) :
    IncidenceChow.mul a (IncidenceChow.add b c) =
      IncidenceChow.add (IncidenceChow.mul a b) (IncidenceChow.mul a c) := by
  change IncidenceChow.mul a ⟨b.c0 + c.c0, b.h1 + c.h1, b.x1 + c.x1, b.hx1 + c.hx1,
    b.x2 + c.x2, b.hx2 + c.hx2, b.x3 + c.x3, b.hx3 + c.hx3⟩ = _
  unfold IncidenceChow.mul
  dsimp only
  apply IncidenceChow.add_zip <;> apply IncidenceChow.add_zip <;> apply IncidenceChow.add_zip <;>
    exact IncidenceChow.add_smul _ _ _

private theorem IncidenceChow.mul_add_left (a b c : IncidenceChow) :
    IncidenceChow.mul (IncidenceChow.add a b) c =
      IncidenceChow.add (IncidenceChow.mul a c) (IncidenceChow.mul b c) := by
  unfold IncidenceChow.mul
  simp only [IncidenceChow.mulH_add, IncidenceChow.mulXi_add, IncidenceChow.smul_add]
  apply IncidenceChow.add_zip <;> apply IncidenceChow.add_zip <;> apply IncidenceChow.add_zip <;>
    rfl

private theorem IncidenceChow.mul_smul_left (k : Int) (a b : IncidenceChow) :
    IncidenceChow.mul (IncidenceChow.smul k a) b = IncidenceChow.smul k (IncidenceChow.mul a b) := by
  unfold IncidenceChow.mul
  simp only [IncidenceChow.mulH_smul, IncidenceChow.mulXi_smul, IncidenceChow.smul_add,
    IncidenceChow.smul_smul, Int.mul_comm k]

private theorem IncidenceChow.mul_mulH_left (a b : IncidenceChow) :
    IncidenceChow.mul a.mulH b = (IncidenceChow.mul a b).mulH := by
  unfold IncidenceChow.mul
  simp only [IncidenceChow.mulH_add, IncidenceChow.mulH_smul, IncidenceChow.mulH_mulXi]

private theorem IncidenceChow.mul_mulXi_left (a b : IncidenceChow) :
    IncidenceChow.mul a.mulXi b = (IncidenceChow.mul a b).mulXi := by
  unfold IncidenceChow.mul
  simp only [IncidenceChow.mulXi_add, IncidenceChow.mulXi_smul, ← IncidenceChow.mulH_mulXi]

private theorem IncidenceChow.mul_one (a : IncidenceChow) :
    IncidenceChow.mul a IncidenceChow.one = a := by
  cases a
  apply IncidenceChow.ext <;> dsimp [IncidenceChow.mul, IncidenceChow.one, IncidenceChow.mulH,
    IncidenceChow.mulXi, IncidenceChow.smul, IncidenceChow.add] <;> omega

private theorem IncidenceChow.one_mul (b : IncidenceChow) :
    IncidenceChow.mul IncidenceChow.one b = b := by
  cases b
  apply IncidenceChow.ext <;> dsimp [IncidenceChow.mul, IncidenceChow.one, IncidenceChow.mulH,
    IncidenceChow.mulXi, IncidenceChow.smul, IncidenceChow.add] <;> omega

private theorem IncidenceChow.mul_comm (a b : IncidenceChow) :
    IncidenceChow.mul a b = IncidenceChow.mul b a := by
  have h : IncidenceChow.mul (IncidenceChow.mul IncidenceChow.one a) b =
      IncidenceChow.mul b a := by
    conv =>
      lhs
      arg 1
      unfold IncidenceChow.mul
    simp only [IncidenceChow.mul_add_left, IncidenceChow.mul_smul_left,
      IncidenceChow.mul_mulH_left, IncidenceChow.mul_mulXi_left, IncidenceChow.one_mul]
    rfl
  rwa [IncidenceChow.one_mul] at h

private theorem IncidenceChow.mul_smul_right (k : Int) (a b : IncidenceChow) :
    IncidenceChow.mul a (IncidenceChow.smul k b) = IncidenceChow.smul k (IncidenceChow.mul a b) := by
  rw [IncidenceChow.mul_comm, IncidenceChow.mul_smul_left, IncidenceChow.mul_comm]

private theorem IncidenceChow.mul_mulH_right (a b : IncidenceChow) :
    IncidenceChow.mul a b.mulH = (IncidenceChow.mul a b).mulH := by
  rw [IncidenceChow.mul_comm, IncidenceChow.mul_mulH_left, IncidenceChow.mul_comm]

private theorem IncidenceChow.mul_mulXi_right (a b : IncidenceChow) :
    IncidenceChow.mul a b.mulXi = (IncidenceChow.mul a b).mulXi := by
  rw [IncidenceChow.mul_comm, IncidenceChow.mul_mulXi_left, IncidenceChow.mul_comm]

private theorem IncidenceChow.mul_assoc (a b c : IncidenceChow) :
    IncidenceChow.mul (IncidenceChow.mul a b) c =
      IncidenceChow.mul a (IncidenceChow.mul b c) := by
  symm
  conv =>
    lhs
    arg 2
    unfold IncidenceChow.mul
  simp only [IncidenceChow.mul_add_right, IncidenceChow.mul_smul_right,
    IncidenceChow.mul_mulH_right, IncidenceChow.mul_mulXi_right]
  rfl

private theorem pullbackC0_hom (a b : IncidenceChow) :
    pullbackC0 (IncidenceChow.add a b) = LineChow.add (pullbackC0 a) (pullbackC0 b) ∧
    pullbackC0 (IncidenceChow.mul a b) = LineChow.mul (pullbackC0 a) (pullbackC0 b) := by
  cases a with
  | mk ac0 ah1 ax1 ahx1 ax2 ahx2 ax3 ahx3 =>
    cases b with
    | mk bc0 bh1 bx1 bhx1 bx2 bhx2 bx3 bhx3 =>
      constructor
      · dsimp [pullbackC0, IncidenceChow.add, LineChow.add]
        congr 1; omega
      · dsimp [pullbackC0, IncidenceChow.mul, IncidenceChow.mulH, IncidenceChow.mulXi,
          IncidenceChow.smul, IncidenceChow.add, LineChow.mul]
        congr 1
        · simp only [Int.mul_zero, Int.add_zero]
          exact Int.mul_comm bc0 ac0
        · simp only [Int.mul_zero, Int.add_zero, Int.mul_sub, Int.sub_mul]
          rw [Int.mul_comm bc0 ah1, Int.mul_comm bh1 ac0, Int.mul_comm bc0 ax1,
            Int.mul_comm bx1 ac0]
          omega

/-! ### Part 3: Fano-Tyurin K3 hyperplane count -/

private theorem k3_data_values (d : K3HyperplaneData) :
    d.scrollClassCoeff = 80 ∧
    d.lineSelfInt = -2 ∧
    d.residualDotL = 82 ∧
    d.incidentCount = 81 ∧
    d.incidentCount = fultonIncidentCount := by
  have hdeg : scrollDegreeGr25 = 320 := rfl
  have hfult : fultonIncidentCount = 81 := rfl
  have h1 : d.scrollClassCoeff = 80 := by
    have := d.scrollClass_eq
    omega
  have h2 : d.lineSelfInt = -2 := by
    have := d.adjunction_eq
    omega
  have h3 : d.residualDotL = 82 := by
    have := d.scrollRestrict_eq
    omega
  have h4 : d.incidentCount = 81 := by
    have := d.incidentCount_eq
    omega
  exact ⟨h1, h2, h3, h4, by omega⟩

private def canonicalK3Data : K3HyperplaneData where
  scrollClassCoeff := 80
  lineSelfInt := -2
  residualDotL := 82
  incidentCount := 81
  scrollClass_eq := rfl
  adjunction_eq := rfl
  scrollRestrict_eq := rfl
  incidentCount_eq := rfl

/-! ### Part 4: Explicit Hilbert-Burch realization of `N_{L|X} ≅ 𝒪_L ⊕ 𝒪_L(-1)` -/

private theorem int_cube_eq_zero (x : Int) (h : x * x * x = 0) : x = 0 := by
  cases Int.mul_eq_zero.mp h with
  | inl h2 =>
    cases Int.mul_eq_zero.mp h2 with
    | inl hx => exact hx
    | inr hx => exact hx
  | inr hx => exact hx

private theorem mulX0_cube_apply {d : Nat} (p : HomogPoly d) (k : Fin (d + 4)) :
    HomogPoly.mulX0 (HomogPoly.mulX0 (HomogPoly.mulX0 p)) k =
      if h : k.val < d + 1 then p ⟨k.val, h⟩ else 0 := by
  refine Decidable.byCases (p := k.val < d + 1) (fun h1 => ?_) (fun h1 => ?_)
  · have h2 : k.val < d + 2 := by omega
    have h3 : k.val < d + 3 := by omega
    unfold HomogPoly.mulX0
    rw [dif_pos h3, dif_pos h2, dif_pos h1]
  · rw [dif_neg h1]
    unfold HomogPoly.mulX0
    refine Decidable.byCases (p := k.val < d + 3) (fun h3 => ?_) (fun h3 => ?_)
    · rw [dif_pos h3]
      refine Decidable.byCases (p := k.val < d + 2) (fun h2 => ?_) (fun h2 => ?_)
      · rw [dif_pos h2, dif_neg h1]
      · rw [dif_neg h2]
    · rw [dif_neg h3]

private theorem mulX0_mulX1_sq_apply {d : Nat} (p : HomogPoly d) (k : Fin (d + 4)) :
    HomogPoly.mulX0 (HomogPoly.mulX1 (HomogPoly.mulX1 p)) k =
      if h : 2 ≤ k.val ∧ k.val < d + 3 then p ⟨k.val - 2, by omega⟩ else 0 := by
  refine Decidable.byCases (p := 2 ≤ k.val ∧ k.val < d + 3) (fun hok => ?_) (fun hno => ?_)
  · have hlt : k.val < d + 3 := hok.2
    have h1 : 0 < k.val := by omega
    have h2 : 0 < k.val - 1 := by omega
    unfold HomogPoly.mulX0 HomogPoly.mulX1
    rw [dif_pos hlt, dif_pos h1, dif_pos h2, dif_pos hok]
    exact congrArg p (Fin.ext (by dsimp; omega))
  · rw [dif_neg hno]
    unfold HomogPoly.mulX0 HomogPoly.mulX1
    refine Decidable.byCases (p := k.val < d + 3) (fun hlt => ?_) (fun hlt => ?_)
    · rw [dif_pos hlt]
      refine Decidable.byCases (p := 0 < k.val) (fun h1 => ?_) (fun h1 => ?_)
      · rw [dif_pos h1]
        have h2 : ¬ 0 < k.val - 1 := by omega
        rw [dif_neg h2]
      · rw [dif_neg h1]
    · rw [dif_neg hlt]

private theorem mulX1_cube_apply {d : Nat} (p : HomogPoly d) (k : Fin (d + 4)) :
    HomogPoly.mulX1 (HomogPoly.mulX1 (HomogPoly.mulX1 p)) k =
      if h : 3 ≤ k.val then p ⟨k.val - 3, by omega⟩ else 0 := by
  refine Decidable.byCases (p := 3 ≤ k.val) (fun hok => ?_) (fun hno => ?_)
  · have h1 : 0 < k.val := by omega
    have h2 : 0 < k.val - 1 := by omega
    have h3 : 0 < k.val - 1 - 1 := by omega
    unfold HomogPoly.mulX1
    rw [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos hok]
    exact congrArg p (Fin.ext (by dsimp; omega))
  · rw [dif_neg hno]
    unfold HomogPoly.mulX1
    refine Decidable.byCases (p := 0 < k.val) (fun h1 => ?_) (fun h1 => ?_)
    · rw [dif_pos h1]
      refine Decidable.byCases (p := 0 < k.val - 1) (fun h2 => ?_) (fun h2 => ?_)
      · rw [dif_pos h2]
        have h3 : ¬ 0 < k.val - 1 - 1 := by omega
        rw [dif_neg h3]
      · rw [dif_neg h2]
    · rw [dif_neg h1]

private theorem cubicPartialMap_apply {d : Nat} (p2 p3 p4 : HomogPoly d) (k : Fin (d + 4)) :
    cubicPartialMap p2 p3 p4 k =
      (if h : k.val < d + 1 then p2 ⟨k.val, h⟩ else 0) +
      (if h : 2 ≤ k.val ∧ k.val < d + 3 then p3 ⟨k.val - 2, by omega⟩ else 0) +
      (if h : 3 ≤ k.val then p4 ⟨k.val - 3, by omega⟩ else 0) := by
  unfold cubicPartialMap HomogPoly.add
  rw [mulX0_cube_apply, mulX0_mulX1_sq_apply, mulX1_cube_apply]

private theorem syzygy_deg0 (p2 p3 p4 : HomogPoly 1) :
    cubicPartialMap p2 p3 p4 = HomogPoly.zero 4 ↔
    ∃ u : HomogPoly 0,
      (p2 = HomogPoly.zero 1 ∧ p3 = HomogPoly.mulX1 u ∧
        p4 = HomogPoly.neg (HomogPoly.mulX0 u)) ∧
      ∀ u' : HomogPoly 0,
        (p2 = HomogPoly.zero 1 ∧ p3 = HomogPoly.mulX1 u' ∧
          p4 = HomogPoly.neg (HomogPoly.mulX0 u')) → u' = u := by
  constructor
  · intro h
    have hk : ∀ k : Fin 5, cubicPartialMap p2 p3 p4 k = 0 := fun k => congrFun h k
    have h0 : p2 ⟨0, by omega⟩ = 0 := by
      have := hk ⟨0, by omega⟩; rw [cubicPartialMap_apply] at this; simp at this; exact this
    have h1 : p2 ⟨1, by omega⟩ = 0 := by
      have := hk ⟨1, by omega⟩; rw [cubicPartialMap_apply] at this; simp at this; exact this
    have h2 : p3 ⟨0, by omega⟩ = 0 := by
      have := hk ⟨2, by omega⟩; rw [cubicPartialMap_apply] at this; simp at this; exact this
    have h3 : p3 ⟨1, by omega⟩ + p4 ⟨0, by omega⟩ = 0 := by
      have := hk ⟨3, by omega⟩; rw [cubicPartialMap_apply] at this; simp at this; exact this
    have h4 : p4 ⟨1, by omega⟩ = 0 := by
      have := hk ⟨4, by omega⟩; rw [cubicPartialMap_apply] at this; simp at this; exact this
    let u : HomogPoly 0 := fun _ => -p4 ⟨0, by omega⟩
    refine ⟨u, ⟨?_, ?_, ?_⟩, ?_⟩
    · funext ⟨v, hv⟩
      match v, hv with
      | 0, _ => exact h0
      | 1, _ => exact h1
    · funext ⟨v, hv⟩
      match v, hv with
      | 0, _ => exact h2
      | 1, _ => dsimp [HomogPoly.mulX1, u]; change p3 ⟨1, by omega⟩ = -p4 ⟨0, by omega⟩; omega
    · funext ⟨v, hv⟩
      match v, hv with
      | 0, _ => dsimp [HomogPoly.neg, HomogPoly.mulX0, u]; omega
      | 1, _ => dsimp [HomogPoly.neg, HomogPoly.mulX0]; change p4 ⟨1, by omega⟩ = -0; omega
    · intro u' ⟨_, _, hp4⟩
      funext ⟨v, hv⟩
      match v, hv with
      | 0, _ =>
        have h0' := congrFun hp4 ⟨0, by omega⟩
        dsimp [HomogPoly.neg, HomogPoly.mulX0] at h0'
        dsimp [u]
        omega
  · rintro ⟨u, ⟨hp2, hp3, hp4⟩, _⟩
    subst hp2 hp3 hp4
    funext ⟨v, hv⟩
    rw [cubicPartialMap_apply]
    match v, hv with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ =>
      change 0 + u ⟨0, by omega⟩ + (-u ⟨0, by omega⟩) = 0
      omega
    | 4, _ => rfl

private theorem mulX0_sq_apply {d : Nat} (v : HomogPoly d) (k : Fin (d + 3)) :
    HomogPoly.mulX0 (HomogPoly.mulX0 v) k =
      if h : k.val < d + 1 then v ⟨k.val, h⟩ else 0 := by
  refine Decidable.byCases (p := k.val < d + 1) (fun h1 => ?_) (fun h1 => ?_)
  · have h2 : k.val < d + 2 := by omega
    unfold HomogPoly.mulX0
    rw [dif_pos h2, dif_pos h1]
  · rw [dif_neg h1]
    unfold HomogPoly.mulX0
    refine Decidable.byCases (p := k.val < d + 2) (fun h2 => ?_) (fun h2 => ?_)
    · rw [dif_pos h2, dif_neg h1]
    · rw [dif_neg h2]

private theorem mulX1_sq_apply {d : Nat} (v : HomogPoly d) (k : Fin (d + 3)) :
    HomogPoly.mulX1 (HomogPoly.mulX1 v) k =
      if h : 2 ≤ k.val then v ⟨k.val - 2, by omega⟩ else 0 := by
  refine Decidable.byCases (p := 2 ≤ k.val) (fun hok => ?_) (fun hno => ?_)
  · have h1 : 0 < k.val := by omega
    have h2 : 0 < k.val - 1 := by omega
    unfold HomogPoly.mulX1
    rw [dif_pos h1, dif_pos h2, dif_pos hok]
    exact congrArg v (Fin.ext (by dsimp; omega))
  · rw [dif_neg hno]
    unfold HomogPoly.mulX1
    refine Decidable.byCases (p := 0 < k.val) (fun h1 => ?_) (fun h1 => ?_)
    · rw [dif_pos h1]
      have h2 : ¬ 0 < k.val - 1 := by omega
      rw [dif_neg h2]
    · rw [dif_neg h1]

private theorem syzygy_deg_succ (m : Nat) (p2 p3 p4 : HomogPoly (m + 2)) :
    cubicPartialMap p2 p3 p4 = HomogPoly.zero (m + 5) ↔
    ∃ uv : HomogPoly (m + 1) × HomogPoly m,
      (p2 = HomogPoly.mulX1 (HomogPoly.mulX1 uv.2) ∧
        p3 = HomogPoly.sub (HomogPoly.mulX1 uv.1)
          (HomogPoly.mulX0 (HomogPoly.mulX0 uv.2)) ∧
        p4 = HomogPoly.neg (HomogPoly.mulX0 uv.1)) ∧
      ∀ uv' : HomogPoly (m + 1) × HomogPoly m,
        (p2 = HomogPoly.mulX1 (HomogPoly.mulX1 uv'.2) ∧
          p3 = HomogPoly.sub (HomogPoly.mulX1 uv'.1)
            (HomogPoly.mulX0 (HomogPoly.mulX0 uv'.2)) ∧
          p4 = HomogPoly.neg (HomogPoly.mulX0 uv'.1)) → uv' = uv := by
  constructor
  · intro h
    have hk : ∀ k : Fin (m + 6), cubicPartialMap p2 p3 p4 k = 0 := fun k => congrFun h k
    let u : HomogPoly (m + 1) := fun i => -p4 ⟨i.val, by omega⟩
    let v : HomogPoly m := fun j => p2 ⟨j.val + 2, by omega⟩
    refine ⟨(u, v), ⟨?_, ?_, ?_⟩, ?_⟩
    · funext i
      rw [mulX1_sq_apply]
      refine Decidable.byCases (p := 2 ≤ i.val) (fun hi => ?_) (fun hi => ?_)
      · rw [dif_pos hi]
        dsimp only [v]
        congr 1
        exact Fin.ext (by dsimp; omega)
      · rw [dif_neg hi]
        have hi0 := hk ⟨i.val, by omega⟩
        rw [cubicPartialMap_apply] at hi0
        have hlt : i.val < m + 3 := by omega
        have hn2 : ¬ (2 ≤ i.val ∧ i.val < m + 5) := by omega
        have hn3 : ¬ 3 ≤ i.val := by omega
        rw [dif_pos hlt, dif_neg hn2, dif_neg hn3] at hi0
        have hidx : (⟨i.val, hlt⟩ : Fin (m + 3)) = i := Fin.ext rfl
        rw [hidx] at hi0
        omega
    · funext i
      dsimp only [HomogPoly.sub]
      rw [mulX0_sq_apply]
      dsimp only [HomogPoly.mulX1]
      have hi2 := hk ⟨i.val + 2, by omega⟩
      rw [cubicPartialMap_apply] at hi2
      have hmid : 2 ≤ i.val + 2 ∧ i.val + 2 < m + 5 := by omega
      rw [dif_pos hmid] at hi2
      have hidx : (⟨i.val + 2 - 2, by omega⟩ : Fin (m + 3)) = i := Fin.ext (by dsimp; omega)
      rw [hidx] at hi2
      refine Decidable.byCases (p := 0 < i.val) (fun hi0 => ?_) (fun hi0 => ?_)
      · rw [dif_pos hi0]
        refine Decidable.byCases (p := i.val < m + 1) (fun him => ?_) (fun him => ?_)
        · rw [dif_pos him]
          have hlt2 : i.val + 2 < m + 3 := by omega
          have hge3 : 3 ≤ i.val + 2 := by omega
          rw [dif_pos hlt2, dif_pos hge3] at hi2
          dsimp only [u, v] at hi2 ⊢
          have h4 : (⟨i.val + 2 - 3, by omega⟩ : Fin (m + 3)) = ⟨i.val - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [h4] at hi2
          omega
        · rw [dif_neg him]
          have hlt2 : ¬ i.val + 2 < m + 3 := by omega
          have hge3 : 3 ≤ i.val + 2 := by omega
          rw [dif_neg hlt2, dif_pos hge3] at hi2
          dsimp only [u]
          have h4 : (⟨i.val + 2 - 3, by omega⟩ : Fin (m + 3)) = ⟨i.val - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [h4] at hi2
          omega
      · rw [dif_neg hi0]
        have him : i.val < m + 1 := by omega
        rw [dif_pos him]
        have hlt2 : i.val + 2 < m + 3 := by omega
        have hge3 : ¬ 3 ≤ i.val + 2 := by omega
        rw [dif_pos hlt2, dif_neg hge3] at hi2
        dsimp only [v] at hi2 ⊢
        omega
    · funext i
      dsimp only [HomogPoly.neg, HomogPoly.mulX0]
      refine Decidable.byCases (p := i.val < m + 2) (fun hi => ?_) (fun hi => ?_)
      · rw [dif_pos hi]
        dsimp only [u]
        have hidx : (⟨i.val, by omega⟩ : Fin (m + 3)) = i := Fin.ext rfl
        rw [hidx]
        omega
      · rw [dif_neg hi]
        have hlast := hk ⟨m + 5, by omega⟩
        rw [cubicPartialMap_apply] at hlast
        have hn1 : ¬ m + 5 < m + 3 := by omega
        have hn2 : ¬ (2 ≤ m + 5 ∧ m + 5 < m + 5) := by omega
        have hge3 : 3 ≤ m + 5 := by omega
        rw [dif_neg hn1, dif_neg hn2, dif_pos hge3] at hlast
        have hidx : (⟨m + 5 - 3, by omega⟩ : Fin (m + 3)) = i := Fin.ext (by dsimp; omega)
        rw [hidx] at hlast
        omega
    · intro ⟨u', v'⟩ ⟨hp2, _, hp4⟩
      congr 1
      · funext i
        have hi := congrFun hp4 ⟨i.val, by omega⟩
        dsimp only [HomogPoly.neg, HomogPoly.mulX0] at hi
        rw [dif_pos i.isLt] at hi
        dsimp only [u]
        have hidx : (⟨i.val, i.isLt⟩ : Fin (m + 2)) = i := Fin.ext rfl
        rw [hidx] at hi
        omega
      · funext j
        have hj := congrFun hp2 ⟨j.val + 2, by omega⟩
        rw [mulX1_sq_apply] at hj
        have hge : 2 ≤ j.val + 2 := by omega
        rw [dif_pos hge] at hj
        have hidx : (⟨j.val + 2 - 2, by omega⟩ : Fin (m + 1)) = j := Fin.ext (by dsimp; omega)
        rw [hidx] at hj
        dsimp only [v] at hj ⊢
        omega
  · rintro ⟨⟨u, v⟩, ⟨hp2, hp3, hp4⟩, _⟩
    subst hp2 hp3 hp4
    funext k
    rw [cubicPartialMap_apply]
    dsimp only [HomogPoly.zero]
    refine Decidable.byCases (p := k.val < m + 3) (fun h1 => ?_) (fun h1 => ?_)
    · rw [dif_pos h1, mulX1_sq_apply]
      refine Decidable.byCases (p := 2 ≤ k.val) (fun h2 => ?_) (fun h2 => ?_)
      · have hmid : 2 ≤ k.val ∧ k.val < m + 5 := by omega
        rw [dif_pos h2, dif_pos hmid]
        dsimp only [HomogPoly.sub]
        rw [mulX0_sq_apply]
        dsimp only [HomogPoly.mulX1]
        have hltv : k.val - 2 < m + 1 := by omega
        rw [dif_pos hltv]
        refine Decidable.byCases (p := 0 < k.val - 2) (fun hpos => ?_) (fun hpos => ?_)
        · have h3 : 3 ≤ k.val := by omega
          rw [dif_pos hpos, dif_pos h3]
          dsimp only [HomogPoly.neg, HomogPoly.mulX0]
          have hltu : k.val - 3 < m + 2 := by omega
          rw [dif_pos hltu]
          have hu : (⟨k.val - 2 - 1, by omega⟩ : Fin (m + 2)) = ⟨k.val - 3, hltu⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hu]
          omega
        · have h3 : ¬ 3 ≤ k.val := by omega
          rw [dif_neg hpos, dif_neg h3]
          omega
      · have hmid : ¬ (2 ≤ k.val ∧ k.val < m + 5) := by omega
        have h3 : ¬ 3 ≤ k.val := by omega
        rw [dif_neg h2, dif_neg hmid, dif_neg h3]
        omega
    · rw [dif_neg h1]
      refine Decidable.byCases (p := 2 ≤ k.val ∧ k.val < m + 5) (fun hmid => ?_) (fun hmid => ?_)
      · rw [dif_pos hmid]
        dsimp only [HomogPoly.sub]
        rw [mulX0_sq_apply]
        dsimp only [HomogPoly.mulX1]
        have hpos : 0 < k.val - 2 := by omega
        have hltv : ¬ k.val - 2 < m + 1 := by omega
        have h3 : 3 ≤ k.val := by omega
        rw [dif_pos hpos, dif_neg hltv, dif_pos h3]
        dsimp only [HomogPoly.neg, HomogPoly.mulX0]
        have hltu : k.val - 3 < m + 2 := by omega
        rw [dif_pos hltu]
        have hu : (⟨k.val - 2 - 1, by omega⟩ : Fin (m + 2)) = ⟨k.val - 3, hltu⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hu]
        omega
      · have h3 : 3 ≤ k.val := by omega
        rw [dif_neg hmid, dif_pos h3]
        dsimp only [HomogPoly.neg, HomogPoly.mulX0]
        have hltu : ¬ k.val - 3 < m + 2 := by omega
        rw [dif_neg hltu]
        omega

end OMA.P_mo_354243

open OMA.S_mo_354243 OMA.P_mo_354243 in
theorem OMA.solution : type_of% @OMA.S_mo_354243.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    exact ⟨Gr25Chow.add_assoc x y z, Gr25Chow.add_comm x y, Gr25Chow.add_zero x,
      Gr25Chow.add_neg x, Gr25Chow.mul_assoc x y z, Gr25Chow.mul_comm x y,
      Gr25Chow.mul_one x, Gr25Chow.mul_add_right x y z⟩
  · exact ⟨rfl, rfl⟩
  · exact splitting_identity
  · rfl
  · rfl
  · intro a b c
    exact ⟨IncidenceChow.add_assoc a b c, IncidenceChow.add_comm a b, IncidenceChow.add_zero a,
      IncidenceChow.add_neg a, IncidenceChow.mul_assoc a b c, IncidenceChow.mul_comm a b,
      IncidenceChow.mul_one a, IncidenceChow.mul_add_right a b c⟩
  · exact ⟨rfl, rfl⟩
  · exact pullbackC0_hom
  · rfl
  · rfl
  · rfl
  · rfl
  · exact k3_data_values
  · intro d1 d2
    have h1 := (k3_data_values d1).2.2.2.1
    have h2 := (k3_data_values d2).2.2.2.1
    omega
  · exact ⟨canonicalK3Data, rfl⟩
  · intro x0 x1 hx0 _ hx1
    exact ⟨int_cube_eq_zero x0 hx0, int_cube_eq_zero x1 hx1⟩
  · exact syzygy_deg0
  · exact syzygy_deg_succ
