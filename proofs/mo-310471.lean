import OMAStatements.S_mo_310471
import Mathlib

namespace OMA.S_mo_310471

open CategoryTheory CategoryTheory.Abelian

/-- The 7-dimensional connected `ℚ`-algebra of 3x3 upper-triangular matrices over `ℚ[ε]/(ε^2)`
modulo killing `ε` outside the `(3,3)`-entry. -/
private structure Alg7 where
  x11 : ℚ
  x12 : ℚ
  x13 : ℚ
  x22 : ℚ
  x23 : ℚ
  x33 : ℚ
  y33 : ℚ

private lemma Alg7.ext {a b : Alg7}
    (h11 : a.x11 = b.x11) (h12 : a.x12 = b.x12) (h13 : a.x13 = b.x13)
    (h22 : a.x22 = b.x22) (h23 : a.x23 = b.x23) (h33 : a.x33 = b.x33)
    (hy : a.y33 = b.y33) : a = b := by
  cases a; cases b; simp_all

private def alg7Add (a b : Alg7) : Alg7 :=
  ⟨a.x11 + b.x11, a.x12 + b.x12, a.x13 + b.x13,
   a.x22 + b.x22, a.x23 + b.x23, a.x33 + b.x33, a.y33 + b.y33⟩

private def alg7Zero : Alg7 := ⟨0, 0, 0, 0, 0, 0, 0⟩
private def alg7One : Alg7 := ⟨1, 0, 0, 1, 0, 1, 0⟩
private def alg7Neg (a : Alg7) : Alg7 :=
  ⟨-a.x11, -a.x12, -a.x13, -a.x22, -a.x23, -a.x33, -a.y33⟩
private def alg7Sub (a b : Alg7) : Alg7 :=
  ⟨a.x11 - b.x11, a.x12 - b.x12, a.x13 - b.x13,
   a.x22 - b.x22, a.x23 - b.x23, a.x33 - b.x33, a.y33 - b.y33⟩

private def alg7Mul (a b : Alg7) : Alg7 :=
  ⟨a.x11 * b.x11,
   a.x11 * b.x12 + a.x12 * b.x22,
   a.x11 * b.x13 + a.x12 * b.x23 + a.x13 * b.x33,
   a.x22 * b.x22,
   a.x22 * b.x23 + a.x23 * b.x33,
   a.x33 * b.x33,
   a.x33 * b.y33 + a.y33 * b.x33⟩

private lemma alg7Add_assoc (a b c : Alg7) : alg7Add (alg7Add a b) c = alg7Add a (alg7Add b c) := by
  apply Alg7.ext <;> (dsimp [alg7Add]; ring)
private lemma alg7Zero_add (a : Alg7) : alg7Add alg7Zero a = a := by
  apply Alg7.ext <;> (dsimp [alg7Add, alg7Zero]; ring)
private lemma alg7Add_zero (a : Alg7) : alg7Add a alg7Zero = a := by
  apply Alg7.ext <;> (dsimp [alg7Add, alg7Zero]; ring)
private lemma alg7Add_comm (a b : Alg7) : alg7Add a b = alg7Add b a := by
  apply Alg7.ext <;> (dsimp [alg7Add]; ring)
private lemma alg7Neg_add_cancel (a : Alg7) : alg7Add (alg7Neg a) a = alg7Zero := by
  apply Alg7.ext <;> (dsimp [alg7Add, alg7Neg, alg7Zero]; ring)
private lemma alg7Sub_eq (a b : Alg7) : alg7Sub a b = alg7Add a (alg7Neg b) := by
  apply Alg7.ext <;> (dsimp [alg7Sub, alg7Add, alg7Neg]; ring)
private lemma alg7Mul_assoc (a b c : Alg7) : alg7Mul (alg7Mul a b) c = alg7Mul a (alg7Mul b c) := by
  apply Alg7.ext <;> (dsimp [alg7Mul]; ring)
private lemma alg7One_mul (a : Alg7) : alg7Mul alg7One a = a := by
  apply Alg7.ext <;> (dsimp [alg7Mul, alg7One]; ring)
private lemma alg7Mul_one (a : Alg7) : alg7Mul a alg7One = a := by
  apply Alg7.ext <;> (dsimp [alg7Mul, alg7One]; ring)
private lemma alg7Left_distrib (a b c : Alg7) :
    alg7Mul a (alg7Add b c) = alg7Add (alg7Mul a b) (alg7Mul a c) := by
  apply Alg7.ext <;> (dsimp [alg7Mul, alg7Add]; ring)
private lemma alg7Right_distrib (a b c : Alg7) :
    alg7Mul (alg7Add a b) c = alg7Add (alg7Mul a c) (alg7Mul b c) := by
  apply Alg7.ext <;> (dsimp [alg7Mul, alg7Add]; ring)
private lemma alg7Zero_mul (a : Alg7) : alg7Mul alg7Zero a = alg7Zero := by
  apply Alg7.ext <;> (dsimp [alg7Mul, alg7Zero]; ring)
private lemma alg7Mul_zero (a : Alg7) : alg7Mul a alg7Zero = alg7Zero := by
  apply Alg7.ext <;> (dsimp [alg7Mul, alg7Zero]; ring)

private instance : Ring Alg7 where
  add := alg7Add
  zero := alg7Zero
  neg := alg7Neg
  sub := alg7Sub
  mul := alg7Mul
  one := alg7One
  add_assoc := alg7Add_assoc
  zero_add := alg7Zero_add
  add_zero := alg7Add_zero
  add_comm := alg7Add_comm
  neg_add_cancel := alg7Neg_add_cancel
  sub_eq_add_neg := alg7Sub_eq
  nsmul n a := ⟨n • a.x11, n • a.x12, n • a.x13, n • a.x22, n • a.x23, n • a.x33, n • a.y33⟩
  nsmul_zero _ := by apply Alg7.ext <;> exact zero_smul ℕ _
  nsmul_succ _ _ := by apply Alg7.ext <;> exact succ_nsmul _ _
  zsmul n a := ⟨n • a.x11, n • a.x12, n • a.x13, n • a.x22, n • a.x23, n • a.x33, n • a.y33⟩
  zsmul_zero' _ := by apply Alg7.ext <;> exact zero_smul ℤ _
  zsmul_succ' n _ := by apply Alg7.ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by apply Alg7.ext <;> exact SubNegMonoid.zsmul_neg' n _
  mul_assoc := alg7Mul_assoc
  one_mul := alg7One_mul
  mul_one := alg7Mul_one
  left_distrib := alg7Left_distrib
  right_distrib := alg7Right_distrib
  zero_mul := alg7Zero_mul
  mul_zero := alg7Mul_zero

@[local simp] private lemma alg7_zero_x11 : (0 : Alg7).x11 = 0 := rfl
@[local simp] private lemma alg7_zero_x12 : (0 : Alg7).x12 = 0 := rfl
@[local simp] private lemma alg7_zero_x13 : (0 : Alg7).x13 = 0 := rfl
@[local simp] private lemma alg7_zero_x22 : (0 : Alg7).x22 = 0 := rfl
@[local simp] private lemma alg7_zero_x23 : (0 : Alg7).x23 = 0 := rfl
@[local simp] private lemma alg7_zero_x33 : (0 : Alg7).x33 = 0 := rfl
@[local simp] private lemma alg7_zero_y33 : (0 : Alg7).y33 = 0 := rfl

@[local simp] private lemma alg7_one_x11 : (1 : Alg7).x11 = 1 := rfl
@[local simp] private lemma alg7_one_x12 : (1 : Alg7).x12 = 0 := rfl
@[local simp] private lemma alg7_one_x13 : (1 : Alg7).x13 = 0 := rfl
@[local simp] private lemma alg7_one_x22 : (1 : Alg7).x22 = 1 := rfl
@[local simp] private lemma alg7_one_x23 : (1 : Alg7).x23 = 0 := rfl
@[local simp] private lemma alg7_one_x33 : (1 : Alg7).x33 = 1 := rfl
@[local simp] private lemma alg7_one_y33 : (1 : Alg7).y33 = 0 := rfl

@[local simp] private lemma alg7_add_x11 (a b : Alg7) : (a + b).x11 = a.x11 + b.x11 := rfl
@[local simp] private lemma alg7_add_x12 (a b : Alg7) : (a + b).x12 = a.x12 + b.x12 := rfl
@[local simp] private lemma alg7_add_x13 (a b : Alg7) : (a + b).x13 = a.x13 + b.x13 := rfl
@[local simp] private lemma alg7_add_x22 (a b : Alg7) : (a + b).x22 = a.x22 + b.x22 := rfl
@[local simp] private lemma alg7_add_x23 (a b : Alg7) : (a + b).x23 = a.x23 + b.x23 := rfl
@[local simp] private lemma alg7_add_x33 (a b : Alg7) : (a + b).x33 = a.x33 + b.x33 := rfl
@[local simp] private lemma alg7_add_y33 (a b : Alg7) : (a + b).y33 = a.y33 + b.y33 := rfl

@[local simp] private lemma alg7_mul_x11 (a b : Alg7) : (a * b).x11 = a.x11 * b.x11 := rfl
@[local simp] private lemma alg7_mul_x12 (a b : Alg7) :
    (a * b).x12 = a.x11 * b.x12 + a.x12 * b.x22 := rfl
@[local simp] private lemma alg7_mul_x13 (a b : Alg7) :
    (a * b).x13 = a.x11 * b.x13 + a.x12 * b.x23 + a.x13 * b.x33 := rfl
@[local simp] private lemma alg7_mul_x22 (a b : Alg7) : (a * b).x22 = a.x22 * b.x22 := rfl
@[local simp] private lemma alg7_mul_x23 (a b : Alg7) :
    (a * b).x23 = a.x22 * b.x23 + a.x23 * b.x33 := rfl
@[local simp] private lemma alg7_mul_x33 (a b : Alg7) : (a * b).x33 = a.x33 * b.x33 := rfl
@[local simp] private lemma alg7_mul_y33 (a b : Alg7) :
    (a * b).y33 = a.x33 * b.y33 + a.y33 * b.x33 := rfl

private instance : Module ℚ Alg7 where
  smul c a := ⟨c * a.x11, c * a.x12, c * a.x13, c * a.x22, c * a.x23, c * a.x33, c * a.y33⟩
  one_smul _ := by apply Alg7.ext <;> exact one_mul _
  mul_smul _ _ _ := by apply Alg7.ext <;> exact mul_assoc _ _ _
  smul_zero _ := by apply Alg7.ext <;> exact mul_zero _
  smul_add _ _ _ := by apply Alg7.ext <;> exact mul_add _ _ _
  add_smul _ _ _ := by apply Alg7.ext <;> exact add_mul _ _ _
  zero_smul _ := by apply Alg7.ext <;> exact zero_mul _

@[local simp] private lemma alg7_smul_x11 (c : ℚ) (a : Alg7) : (c • a).x11 = c * a.x11 := rfl
@[local simp] private lemma alg7_smul_x12 (c : ℚ) (a : Alg7) : (c • a).x12 = c * a.x12 := rfl
@[local simp] private lemma alg7_smul_x13 (c : ℚ) (a : Alg7) : (c • a).x13 = c * a.x13 := rfl
@[local simp] private lemma alg7_smul_x22 (c : ℚ) (a : Alg7) : (c • a).x22 = c * a.x22 := rfl
@[local simp] private lemma alg7_smul_x23 (c : ℚ) (a : Alg7) : (c • a).x23 = c * a.x23 := rfl
@[local simp] private lemma alg7_smul_x33 (c : ℚ) (a : Alg7) : (c • a).x33 = c * a.x33 := rfl
@[local simp] private lemma alg7_smul_y33 (c : ℚ) (a : Alg7) : (c • a).y33 = c * a.y33 := rfl

private def alg7OfRat (c : ℚ) : Alg7 := ⟨c, 0, 0, c, 0, c, 0⟩

private def alg7AlgMap : ℚ →+* Alg7 where
  toFun := alg7OfRat
  map_one' := rfl
  map_mul' c d := by apply Alg7.ext <;> simp [alg7OfRat]
  map_zero' := rfl
  map_add' c d := by apply Alg7.ext <;> simp [alg7OfRat]

private lemma alg7AlgMap_comm (c : ℚ) (a : Alg7) : alg7AlgMap c * a = a * alg7AlgMap c := by
  have h : alg7AlgMap c = alg7OfRat c := rfl
  rw [h]
  apply Alg7.ext <;> (simp [alg7OfRat]; ring)

private lemma alg7AlgMap_smul (c : ℚ) (a : Alg7) : c • a = alg7AlgMap c * a := by
  have h : alg7AlgMap c = alg7OfRat c := rfl
  rw [h]
  apply Alg7.ext <;> simp [alg7OfRat]

private instance : Algebra ℚ Alg7 where
  algebraMap := alg7AlgMap
  commutes' := alg7AlgMap_comm
  smul_def' := alg7AlgMap_smul

@[local simp] private lemma alg7_algMap_x11 (c : ℚ) : (algebraMap ℚ Alg7 c).x11 = c := rfl
@[local simp] private lemma alg7_algMap_x12 (c : ℚ) : (algebraMap ℚ Alg7 c).x12 = 0 := rfl
@[local simp] private lemma alg7_algMap_x13 (c : ℚ) : (algebraMap ℚ Alg7 c).x13 = 0 := rfl
@[local simp] private lemma alg7_algMap_x22 (c : ℚ) : (algebraMap ℚ Alg7 c).x22 = c := rfl
@[local simp] private lemma alg7_algMap_x23 (c : ℚ) : (algebraMap ℚ Alg7 c).x23 = 0 := rfl
@[local simp] private lemma alg7_algMap_x33 (c : ℚ) : (algebraMap ℚ Alg7 c).x33 = c := rfl
@[local simp] private lemma alg7_algMap_y33 (c : ℚ) : (algebraMap ℚ Alg7 c).y33 = 0 := rfl

private def alg7EquivFin7 : Alg7 ≃ₗ[ℚ] (Fin 7 → ℚ) where
  toFun a i := match i with
    | ⟨0, _⟩ => a.x11
    | ⟨1, _⟩ => a.x12
    | ⟨2, _⟩ => a.x13
    | ⟨3, _⟩ => a.x22
    | ⟨4, _⟩ => a.x23
    | ⟨5, _⟩ => a.x33
    | ⟨6, _⟩ => a.y33
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6⟩
  left_inv a := by cases a; rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

private instance : FiniteDimensional ℚ Alg7 :=
  Module.Finite.equiv alg7EquivFin7.symm

private def alg7_e1 : Alg7 := ⟨1, 0, 0, 0, 0, 0, 0⟩
private def alg7_e2 : Alg7 := ⟨0, 0, 0, 1, 0, 0, 0⟩
private def alg7_e3 : Alg7 := ⟨0, 0, 0, 0, 0, 1, 0⟩
private def alg7_e12 : Alg7 := ⟨0, 1, 0, 0, 0, 0, 0⟩
private def alg7_e23 : Alg7 := ⟨0, 0, 0, 0, 1, 0, 0⟩
private def alg7_eps : Alg7 := ⟨0, 0, 0, 0, 0, 0, 1⟩

private lemma alg7_isConnected : IsConnectedAlgebra Alg7 := by
  refine ⟨⟨⟨1, 0, fun h => by
    have h1 := congrArg Alg7.x11 h
    simp at h1⟩⟩, ?_⟩
  intro e hcent hidem
  have hc1 := congrArg Alg7.x12 (hcent alg7_e12)
  have hc2 := congrArg Alg7.x23 (hcent alg7_e23)
  have hc3 := congrArg Alg7.x12 (hcent alg7_e1)
  have hc4 := congrArg Alg7.x13 (hcent alg7_e1)
  have hc5 := congrArg Alg7.x23 (hcent alg7_e2)
  have hi1 := congrArg Alg7.x11 hidem
  have hi2 := congrArg Alg7.y33 hidem
  simp [alg7_e12, alg7_e23, alg7_e1, alg7_e2] at hc1 hc2 hc3 hc4 hc5 hi1 hi2
  have h01 : e.x11 = 0 ∨ e.x11 = 1 := by
    have hfac : e.x11 * (e.x11 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  rcases h01 with h0 | h1
  · left
    have h33 : e.x33 = 0 := by linarith
    have hy : e.y33 = 0 := by rw [h33] at hi2; linarith
    apply Alg7.ext <;> simp <;> linarith
  · right
    have h33 : e.x33 = 1 := by linarith
    have hy : e.y33 = 0 := by rw [h33] at hi2; linarith
    apply Alg7.ext <;> simp <;> linarith

/-! ### Simple and projective right `Alg7`-modules -/

private structure S1Mod where
  val : ℚ

private structure S2Mod where
  val : ℚ

private structure S3Mod where
  val : ℚ

private structure P1Mod where
  c11 : ℚ
  c12 : ℚ
  c13 : ℚ

private structure P2Mod where
  c22 : ℚ
  c23 : ℚ

private structure P3Mod where
  c33 : ℚ
  d33 : ℚ

private lemma S1Mod.ext {a b : S1Mod} (h : a.val = b.val) : a = b := by cases a; cases b; simpa
private lemma S2Mod.ext {a b : S2Mod} (h : a.val = b.val) : a = b := by cases a; cases b; simpa
private lemma S3Mod.ext {a b : S3Mod} (h : a.val = b.val) : a = b := by cases a; cases b; simpa
private lemma P1Mod.ext {a b : P1Mod} (h1 : a.c11 = b.c11) (h2 : a.c12 = b.c12) (h3 : a.c13 = b.c13) :
    a = b := by cases a; cases b; simp_all
private lemma P2Mod.ext {a b : P2Mod} (h1 : a.c22 = b.c22) (h2 : a.c23 = b.c23) :
    a = b := by cases a; cases b; simp_all
private lemma P3Mod.ext {a b : P3Mod} (h1 : a.c33 = b.c33) (h2 : a.d33 = b.d33) :
    a = b := by cases a; cases b; simp_all

private instance : AddCommGroup S1Mod where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero _ := S1Mod.ext (zero_smul ℕ _)
  nsmul_succ _ _ := S1Mod.ext (succ_nsmul _ _)
  zsmul n a := ⟨n • a.val⟩
  zsmul_zero' _ := S1Mod.ext (zero_smul ℤ _)
  zsmul_succ' n _ := S1Mod.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := S1Mod.ext (SubNegMonoid.zsmul_neg' n _)
  add_assoc _ _ _ := S1Mod.ext (add_assoc _ _ _)
  zero_add _ := S1Mod.ext (zero_add _)
  add_zero _ := S1Mod.ext (add_zero _)
  add_comm _ _ := S1Mod.ext (add_comm _ _)
  neg_add_cancel _ := S1Mod.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := S1Mod.ext (sub_eq_add_neg _ _)

private instance : AddCommGroup S2Mod where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero _ := S2Mod.ext (zero_smul ℕ _)
  nsmul_succ _ _ := S2Mod.ext (succ_nsmul _ _)
  zsmul n a := ⟨n • a.val⟩
  zsmul_zero' _ := S2Mod.ext (zero_smul ℤ _)
  zsmul_succ' n _ := S2Mod.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := S2Mod.ext (SubNegMonoid.zsmul_neg' n _)
  add_assoc _ _ _ := S2Mod.ext (add_assoc _ _ _)
  zero_add _ := S2Mod.ext (zero_add _)
  add_zero _ := S2Mod.ext (add_zero _)
  add_comm _ _ := S2Mod.ext (add_comm _ _)
  neg_add_cancel _ := S2Mod.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := S2Mod.ext (sub_eq_add_neg _ _)

private instance : AddCommGroup S3Mod where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero _ := S3Mod.ext (zero_smul ℕ _)
  nsmul_succ _ _ := S3Mod.ext (succ_nsmul _ _)
  zsmul n a := ⟨n • a.val⟩
  zsmul_zero' _ := S3Mod.ext (zero_smul ℤ _)
  zsmul_succ' n _ := S3Mod.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := S3Mod.ext (SubNegMonoid.zsmul_neg' n _)
  add_assoc _ _ _ := S3Mod.ext (add_assoc _ _ _)
  zero_add _ := S3Mod.ext (zero_add _)
  add_zero _ := S3Mod.ext (add_zero _)
  add_comm _ _ := S3Mod.ext (add_comm _ _)
  neg_add_cancel _ := S3Mod.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := S3Mod.ext (sub_eq_add_neg _ _)

private instance : AddCommGroup P1Mod where
  add a b := ⟨a.c11 + b.c11, a.c12 + b.c12, a.c13 + b.c13⟩
  zero := ⟨0, 0, 0⟩
  neg a := ⟨-a.c11, -a.c12, -a.c13⟩
  sub a b := ⟨a.c11 - b.c11, a.c12 - b.c12, a.c13 - b.c13⟩
  nsmul n a := ⟨n • a.c11, n • a.c12, n • a.c13⟩
  nsmul_zero _ := by apply P1Mod.ext <;> exact zero_smul ℕ _
  nsmul_succ _ _ := by apply P1Mod.ext <;> exact succ_nsmul _ _
  zsmul n a := ⟨n • a.c11, n • a.c12, n • a.c13⟩
  zsmul_zero' _ := by apply P1Mod.ext <;> exact zero_smul ℤ _
  zsmul_succ' n _ := by apply P1Mod.ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by apply P1Mod.ext <;> exact SubNegMonoid.zsmul_neg' n _
  add_assoc _ _ _ := by apply P1Mod.ext <;> exact add_assoc _ _ _
  zero_add _ := by apply P1Mod.ext <;> exact zero_add _
  add_zero _ := by apply P1Mod.ext <;> exact add_zero _
  add_comm _ _ := by apply P1Mod.ext <;> exact add_comm _ _
  neg_add_cancel _ := by apply P1Mod.ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by apply P1Mod.ext <;> exact sub_eq_add_neg _ _

private instance : AddCommGroup P2Mod where
  add a b := ⟨a.c22 + b.c22, a.c23 + b.c23⟩
  zero := ⟨0, 0⟩
  neg a := ⟨-a.c22, -a.c23⟩
  sub a b := ⟨a.c22 - b.c22, a.c23 - b.c23⟩
  nsmul n a := ⟨n • a.c22, n • a.c23⟩
  nsmul_zero _ := by apply P2Mod.ext <;> exact zero_smul ℕ _
  nsmul_succ _ _ := by apply P2Mod.ext <;> exact succ_nsmul _ _
  zsmul n a := ⟨n • a.c22, n • a.c23⟩
  zsmul_zero' _ := by apply P2Mod.ext <;> exact zero_smul ℤ _
  zsmul_succ' n _ := by apply P2Mod.ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by apply P2Mod.ext <;> exact SubNegMonoid.zsmul_neg' n _
  add_assoc _ _ _ := by apply P2Mod.ext <;> exact add_assoc _ _ _
  zero_add _ := by apply P2Mod.ext <;> exact zero_add _
  add_zero _ := by apply P2Mod.ext <;> exact add_zero _
  add_comm _ _ := by apply P2Mod.ext <;> exact add_comm _ _
  neg_add_cancel _ := by apply P2Mod.ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by apply P2Mod.ext <;> exact sub_eq_add_neg _ _

private instance : AddCommGroup P3Mod where
  add a b := ⟨a.c33 + b.c33, a.d33 + b.d33⟩
  zero := ⟨0, 0⟩
  neg a := ⟨-a.c33, -a.d33⟩
  sub a b := ⟨a.c33 - b.c33, a.d33 - b.d33⟩
  nsmul n a := ⟨n • a.c33, n • a.d33⟩
  nsmul_zero _ := by apply P3Mod.ext <;> exact zero_smul ℕ _
  nsmul_succ _ _ := by apply P3Mod.ext <;> exact succ_nsmul _ _
  zsmul n a := ⟨n • a.c33, n • a.d33⟩
  zsmul_zero' _ := by apply P3Mod.ext <;> exact zero_smul ℤ _
  zsmul_succ' n _ := by apply P3Mod.ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by apply P3Mod.ext <;> exact SubNegMonoid.zsmul_neg' n _
  add_assoc _ _ _ := by apply P3Mod.ext <;> exact add_assoc _ _ _
  zero_add _ := by apply P3Mod.ext <;> exact zero_add _
  add_zero _ := by apply P3Mod.ext <;> exact add_zero _
  add_comm _ _ := by apply P3Mod.ext <;> exact add_comm _ _
  neg_add_cancel _ := by apply P3Mod.ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by apply P3Mod.ext <;> exact sub_eq_add_neg _ _

private instance : Module Alg7ᵐᵒᵖ S1Mod where
  smul a x := ⟨(MulOpposite.unop a).x11 * x.val⟩
  one_smul x := S1Mod.ext (by change (1 : ℚ) * x.val = x.val; ring)
  mul_smul a b x := S1Mod.ext (by
    change (MulOpposite.unop b).x11 * (MulOpposite.unop a).x11 * x.val =
      (MulOpposite.unop a).x11 * ((MulOpposite.unop b).x11 * x.val); ring)
  smul_zero _ := S1Mod.ext (mul_zero _)
  smul_add _ _ _ := S1Mod.ext (mul_add _ _ _)
  add_smul _ _ _ := S1Mod.ext (add_mul _ _ _)
  zero_smul _ := S1Mod.ext (zero_mul _)

private instance : Module Alg7ᵐᵒᵖ S2Mod where
  smul a x := ⟨(MulOpposite.unop a).x22 * x.val⟩
  one_smul x := S2Mod.ext (by change (1 : ℚ) * x.val = x.val; ring)
  mul_smul a b x := S2Mod.ext (by
    change (MulOpposite.unop b).x22 * (MulOpposite.unop a).x22 * x.val =
      (MulOpposite.unop a).x22 * ((MulOpposite.unop b).x22 * x.val); ring)
  smul_zero _ := S2Mod.ext (mul_zero _)
  smul_add _ _ _ := S2Mod.ext (mul_add _ _ _)
  add_smul _ _ _ := S2Mod.ext (add_mul _ _ _)
  zero_smul _ := S2Mod.ext (zero_mul _)

private instance : Module Alg7ᵐᵒᵖ S3Mod where
  smul a x := ⟨(MulOpposite.unop a).x33 * x.val⟩
  one_smul x := S3Mod.ext (by change (1 : ℚ) * x.val = x.val; ring)
  mul_smul a b x := S3Mod.ext (by
    change (MulOpposite.unop b).x33 * (MulOpposite.unop a).x33 * x.val =
      (MulOpposite.unop a).x33 * ((MulOpposite.unop b).x33 * x.val); ring)
  smul_zero _ := S3Mod.ext (mul_zero _)
  smul_add _ _ _ := S3Mod.ext (mul_add _ _ _)
  add_smul _ _ _ := S3Mod.ext (add_mul _ _ _)
  zero_smul _ := S3Mod.ext (zero_mul _)

@[local simp] private lemma p1_zero_c11 : (0 : P1Mod).c11 = 0 := rfl
@[local simp] private lemma p1_zero_c12 : (0 : P1Mod).c12 = 0 := rfl
@[local simp] private lemma p1_zero_c13 : (0 : P1Mod).c13 = 0 := rfl
@[local simp] private lemma p1_add_c11 (x y : P1Mod) : (x + y).c11 = x.c11 + y.c11 := rfl
@[local simp] private lemma p1_add_c12 (x y : P1Mod) : (x + y).c12 = x.c12 + y.c12 := rfl
@[local simp] private lemma p1_add_c13 (x y : P1Mod) : (x + y).c13 = x.c13 + y.c13 := rfl

private def p1Smul (a : Alg7ᵐᵒᵖ) (x : P1Mod) : P1Mod :=
  let r := MulOpposite.unop a
  ⟨x.c11 * r.x11,
   x.c11 * r.x12 + x.c12 * r.x22,
   x.c11 * r.x13 + x.c12 * r.x23 + x.c13 * r.x33⟩

private lemma p1Smul_one (x : P1Mod) : p1Smul 1 x = x := by
  apply P1Mod.ext <;> (dsimp [p1Smul]; ring)
private lemma p1Smul_mul (a b : Alg7ᵐᵒᵖ) (x : P1Mod) : p1Smul (a * b) x = p1Smul a (p1Smul b x) := by
  apply P1Mod.ext <;> (dsimp [p1Smul]; ring)
private lemma p1Smul_zero (a : Alg7ᵐᵒᵖ) : p1Smul a 0 = 0 := by
  apply P1Mod.ext <;> (dsimp [p1Smul]; ring)
private lemma p1Smul_add (a : Alg7ᵐᵒᵖ) (x y : P1Mod) : p1Smul a (x + y) = p1Smul a x + p1Smul a y := by
  apply P1Mod.ext <;> (dsimp [p1Smul]; ring)
private lemma p1Add_smul (a b : Alg7ᵐᵒᵖ) (x : P1Mod) : p1Smul (a + b) x = p1Smul a x + p1Smul b x := by
  apply P1Mod.ext <;> (dsimp [p1Smul]; ring)
private lemma p1Zero_smul (x : P1Mod) : p1Smul 0 x = 0 := by
  apply P1Mod.ext <;> (dsimp [p1Smul]; ring)

private instance : Module Alg7ᵐᵒᵖ P1Mod where
  smul := p1Smul
  one_smul := p1Smul_one
  mul_smul := p1Smul_mul
  smul_zero := p1Smul_zero
  smul_add := p1Smul_add
  add_smul := p1Add_smul
  zero_smul := p1Zero_smul

@[local simp] private lemma p2_zero_c22 : (0 : P2Mod).c22 = 0 := rfl
@[local simp] private lemma p2_zero_c23 : (0 : P2Mod).c23 = 0 := rfl
@[local simp] private lemma p2_add_c22 (x y : P2Mod) : (x + y).c22 = x.c22 + y.c22 := rfl
@[local simp] private lemma p2_add_c23 (x y : P2Mod) : (x + y).c23 = x.c23 + y.c23 := rfl

private def p2Smul (a : Alg7ᵐᵒᵖ) (x : P2Mod) : P2Mod :=
  let r := MulOpposite.unop a
  ⟨x.c22 * r.x22, x.c22 * r.x23 + x.c23 * r.x33⟩

private lemma p2Smul_one (x : P2Mod) : p2Smul 1 x = x := by
  apply P2Mod.ext <;> (dsimp [p2Smul]; ring)
private lemma p2Smul_mul (a b : Alg7ᵐᵒᵖ) (x : P2Mod) : p2Smul (a * b) x = p2Smul a (p2Smul b x) := by
  apply P2Mod.ext <;> (dsimp [p2Smul]; ring)
private lemma p2Smul_zero (a : Alg7ᵐᵒᵖ) : p2Smul a 0 = 0 := by
  apply P2Mod.ext <;> (dsimp [p2Smul]; ring)
private lemma p2Smul_add (a : Alg7ᵐᵒᵖ) (x y : P2Mod) : p2Smul a (x + y) = p2Smul a x + p2Smul a y := by
  apply P2Mod.ext <;> (dsimp [p2Smul]; ring)
private lemma p2Add_smul (a b : Alg7ᵐᵒᵖ) (x : P2Mod) : p2Smul (a + b) x = p2Smul a x + p2Smul b x := by
  apply P2Mod.ext <;> (dsimp [p2Smul]; ring)
private lemma p2Zero_smul (x : P2Mod) : p2Smul 0 x = 0 := by
  apply P2Mod.ext <;> (dsimp [p2Smul]; ring)

private instance : Module Alg7ᵐᵒᵖ P2Mod where
  smul := p2Smul
  one_smul := p2Smul_one
  mul_smul := p2Smul_mul
  smul_zero := p2Smul_zero
  smul_add := p2Smul_add
  add_smul := p2Add_smul
  zero_smul := p2Zero_smul

@[local simp] private lemma p3_zero_c33 : (0 : P3Mod).c33 = 0 := rfl
@[local simp] private lemma p3_zero_d33 : (0 : P3Mod).d33 = 0 := rfl
@[local simp] private lemma p3_add_c33 (x y : P3Mod) : (x + y).c33 = x.c33 + y.c33 := rfl
@[local simp] private lemma p3_add_d33 (x y : P3Mod) : (x + y).d33 = x.d33 + y.d33 := rfl

private def p3Smul (a : Alg7ᵐᵒᵖ) (x : P3Mod) : P3Mod :=
  let r := MulOpposite.unop a
  ⟨x.c33 * r.x33, x.c33 * r.y33 + x.d33 * r.x33⟩

private lemma p3Smul_one (x : P3Mod) : p3Smul 1 x = x := by
  apply P3Mod.ext <;> (dsimp [p3Smul]; ring)
private lemma p3Smul_mul (a b : Alg7ᵐᵒᵖ) (x : P3Mod) : p3Smul (a * b) x = p3Smul a (p3Smul b x) := by
  apply P3Mod.ext <;> (dsimp [p3Smul]; ring)
private lemma p3Smul_zero (a : Alg7ᵐᵒᵖ) : p3Smul a 0 = 0 := by
  apply P3Mod.ext <;> (dsimp [p3Smul]; ring)
private lemma p3Smul_add (a : Alg7ᵐᵒᵖ) (x y : P3Mod) : p3Smul a (x + y) = p3Smul a x + p3Smul a y := by
  apply P3Mod.ext <;> (dsimp [p3Smul]; ring)
private lemma p3Add_smul (a b : Alg7ᵐᵒᵖ) (x : P3Mod) : p3Smul (a + b) x = p3Smul a x + p3Smul b x := by
  apply P3Mod.ext <;> (dsimp [p3Smul]; ring)
private lemma p3Zero_smul (x : P3Mod) : p3Smul 0 x = 0 := by
  apply P3Mod.ext <;> (dsimp [p3Smul]; ring)

private instance : Module Alg7ᵐᵒᵖ P3Mod where
  smul := p3Smul
  one_smul := p3Smul_one
  mul_smul := p3Smul_mul
  smul_zero := p3Smul_zero
  smul_add := p3Smul_add
  add_smul := p3Add_smul
  zero_smul := p3Zero_smul

@[local simp] private lemma s1_add_val (x y : S1Mod) : (x + y).val = x.val + y.val := rfl
@[local simp] private lemma s1_smul_val (a : Alg7ᵐᵒᵖ) (x : S1Mod) :
    (a • x).val = (MulOpposite.unop a).x11 * x.val := rfl
@[local simp] private lemma s2_add_val (x y : S2Mod) : (x + y).val = x.val + y.val := rfl
@[local simp] private lemma s2_smul_val (a : Alg7ᵐᵒᵖ) (x : S2Mod) :
    (a • x).val = (MulOpposite.unop a).x22 * x.val := rfl
@[local simp] private lemma s3_add_val (x y : S3Mod) : (x + y).val = x.val + y.val := rfl
@[local simp] private lemma s3_smul_val (a : Alg7ᵐᵒᵖ) (x : S3Mod) :
    (a • x).val = (MulOpposite.unop a).x33 * x.val := rfl

@[local simp] private lemma p1_smul_c11 (a : Alg7ᵐᵒᵖ) (x : P1Mod) :
    (a • x).c11 = x.c11 * (MulOpposite.unop a).x11 := rfl
@[local simp] private lemma p1_smul_c12 (a : Alg7ᵐᵒᵖ) (x : P1Mod) :
    (a • x).c12 = x.c11 * (MulOpposite.unop a).x12 + x.c12 * (MulOpposite.unop a).x22 := rfl
@[local simp] private lemma p1_smul_c13 (a : Alg7ᵐᵒᵖ) (x : P1Mod) :
    (a • x).c13 = x.c11 * (MulOpposite.unop a).x13 + x.c12 * (MulOpposite.unop a).x23 +
      x.c13 * (MulOpposite.unop a).x33 := rfl

@[local simp] private lemma p2_smul_c22 (a : Alg7ᵐᵒᵖ) (x : P2Mod) :
    (a • x).c22 = x.c22 * (MulOpposite.unop a).x22 := rfl
@[local simp] private lemma p2_smul_c23 (a : Alg7ᵐᵒᵖ) (x : P2Mod) :
    (a • x).c23 = x.c22 * (MulOpposite.unop a).x23 + x.c23 * (MulOpposite.unop a).x33 := rfl

@[local simp] private lemma p3_smul_c33 (a : Alg7ᵐᵒᵖ) (x : P3Mod) :
    (a • x).c33 = x.c33 * (MulOpposite.unop a).x33 := rfl
@[local simp] private lemma p3_smul_d33 (a : Alg7ᵐᵒᵖ) (x : P3Mod) :
    (a • x).d33 = x.c33 * (MulOpposite.unop a).y33 + x.d33 * (MulOpposite.unop a).x33 := rfl

private abbrev S1Obj : ModuleCat.{0} Alg7ᵐᵒᵖ := ModuleCat.of Alg7ᵐᵒᵖ S1Mod
private abbrev S2Obj : ModuleCat.{0} Alg7ᵐᵒᵖ := ModuleCat.of Alg7ᵐᵒᵖ S2Mod
private abbrev S3Obj : ModuleCat.{0} Alg7ᵐᵒᵖ := ModuleCat.of Alg7ᵐᵒᵖ S3Mod
private abbrev P1Obj : ModuleCat.{0} Alg7ᵐᵒᵖ := ModuleCat.of Alg7ᵐᵒᵖ P1Mod
private abbrev P2Obj : ModuleCat.{0} Alg7ᵐᵒᵖ := ModuleCat.of Alg7ᵐᵒᵖ P2Mod
private abbrev P3Obj : ModuleCat.{0} Alg7ᵐᵒᵖ := ModuleCat.of Alg7ᵐᵒᵖ P3Mod
private abbrev AObj : ModuleCat.{0} Alg7ᵐᵒᵖ := ModuleCat.of Alg7ᵐᵒᵖ Alg7ᵐᵒᵖ

private lemma isSimple_S1 : IsSimpleModule Alg7ᵐᵒᵖ S1Obj :=
  { exists_pair_ne := ⟨⊥, ⊤, fun h => by
      have h1 : (⟨1⟩ : S1Mod) ∈ (⊤ : Submodule Alg7ᵐᵒᵖ S1Mod) := trivial
      rw [← h] at h1
      have h0 := congrArg S1Mod.val h1
      change (1 : ℚ) = 0 at h0
      norm_num at h0⟩
    eq_bot_or_eq_top := fun N => by
      by_cases hN : N = ⊥
      · exact Or.inl hN
      · right
        rw [eq_top_iff]
        intro y _
        have hex : ∃ x ∈ N, x ≠ (0 : S1Mod) := by
          by_contra h
          push Not at h
          apply hN
          ext x
          exact ⟨fun hx => h x hx, fun hx => by rw [hx]; exact N.zero_mem⟩
        rcases hex with ⟨x, hxN, hx0⟩
        have hxval : x.val ≠ 0 := fun hv => hx0 (S1Mod.ext hv)
        have hsmul : MulOpposite.op (algebraMap ℚ Alg7 (y.val * x.val⁻¹)) • x = y := by
          apply S1Mod.ext
          change (y.val * x.val⁻¹) * x.val = y.val
          field_simp
        rw [← hsmul]
        exact N.smul_mem _ hxN }

private lemma isSimple_S2 : IsSimpleModule Alg7ᵐᵒᵖ S2Obj :=
  { exists_pair_ne := ⟨⊥, ⊤, fun h => by
      have h1 : (⟨1⟩ : S2Mod) ∈ (⊤ : Submodule Alg7ᵐᵒᵖ S2Mod) := trivial
      rw [← h] at h1
      have h0 := congrArg S2Mod.val h1
      change (1 : ℚ) = 0 at h0
      norm_num at h0⟩
    eq_bot_or_eq_top := fun N => by
      by_cases hN : N = ⊥
      · exact Or.inl hN
      · right
        rw [eq_top_iff]
        intro y _
        have hex : ∃ x ∈ N, x ≠ (0 : S2Mod) := by
          by_contra h
          push Not at h
          apply hN
          ext x
          exact ⟨fun hx => h x hx, fun hx => by rw [hx]; exact N.zero_mem⟩
        rcases hex with ⟨x, hxN, hx0⟩
        have hxval : x.val ≠ 0 := fun hv => hx0 (S2Mod.ext hv)
        have hsmul : MulOpposite.op (algebraMap ℚ Alg7 (y.val * x.val⁻¹)) • x = y := by
          apply S2Mod.ext
          change (y.val * x.val⁻¹) * x.val = y.val
          field_simp
        rw [← hsmul]
        exact N.smul_mem _ hxN }

private lemma isSimple_S3 : IsSimpleModule Alg7ᵐᵒᵖ S3Obj :=
  { exists_pair_ne := ⟨⊥, ⊤, fun h => by
      have h1 : (⟨1⟩ : S3Mod) ∈ (⊤ : Submodule Alg7ᵐᵒᵖ S3Mod) := trivial
      rw [← h] at h1
      have h0 := congrArg S3Mod.val h1
      change (1 : ℚ) = 0 at h0
      norm_num at h0⟩
    eq_bot_or_eq_top := fun N => by
      by_cases hN : N = ⊥
      · exact Or.inl hN
      · right
        rw [eq_top_iff]
        intro y _
        have hex : ∃ x ∈ N, x ≠ (0 : S3Mod) := by
          by_contra h
          push Not at h
          apply hN
          ext x
          exact ⟨fun hx => h x hx, fun hx => by rw [hx]; exact N.zero_mem⟩
        rcases hex with ⟨x, hxN, hx0⟩
        have hxval : x.val ≠ 0 := fun hv => hx0 (S3Mod.ext hv)
        have hsmul : MulOpposite.op (algebraMap ℚ Alg7 (y.val * x.val⁻¹)) • x = y := by
          apply S3Mod.ext
          change (y.val * x.val⁻¹) * x.val = y.val
          field_simp
        rw [← hsmul]
        exact N.smul_mem _ hxN }

/-! ### Projectivity of `P1`, `P2`, `P3` as retracts of `Alg7ᵐᵒᵖ` -/

private lemma projective_of_retract {X Y : ModuleCat.{0} Alg7ᵐᵒᵖ}
    (i : X ⟶ Y) (r : Y ⟶ X) (h : i ≫ r = 𝟙 X) [Projective Y] : Projective X :=
  ⟨fun f e _ => ⟨i ≫ Projective.factorThru (r ≫ f) e, by
    rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, h, Category.id_comp]⟩⟩

private def p1Incl : P1Obj ⟶ AObj :=
  ModuleCat.ofHom
    { toFun := fun x => MulOpposite.op ⟨x.c11, x.c12, x.c13, 0, 0, 0, 0⟩
      map_add' := fun _ _ => congrArg MulOpposite.op (by apply Alg7.ext <;> simp)
      map_smul' := fun _ _ => congrArg MulOpposite.op (by apply Alg7.ext <;> simp) }

private def p1Proj : AObj ⟶ P1Obj :=
  ModuleCat.ofHom
    { toFun := fun a => ⟨(MulOpposite.unop a).x11, (MulOpposite.unop a).x12, (MulOpposite.unop a).x13⟩
      map_add' := fun _ _ => by apply P1Mod.ext <;> simp
      map_smul' := fun _ _ => by apply P1Mod.ext <;> simp }

private def p2Incl : P2Obj ⟶ AObj :=
  ModuleCat.ofHom
    { toFun := fun x => MulOpposite.op ⟨0, 0, 0, x.c22, x.c23, 0, 0⟩
      map_add' := fun _ _ => congrArg MulOpposite.op (by apply Alg7.ext <;> simp)
      map_smul' := fun _ _ => congrArg MulOpposite.op (by apply Alg7.ext <;> simp) }

private def p2Proj : AObj ⟶ P2Obj :=
  ModuleCat.ofHom
    { toFun := fun a => ⟨(MulOpposite.unop a).x22, (MulOpposite.unop a).x23⟩
      map_add' := fun _ _ => by apply P2Mod.ext <;> simp
      map_smul' := fun _ _ => by apply P2Mod.ext <;> simp }

private def p3Incl : P3Obj ⟶ AObj :=
  ModuleCat.ofHom
    { toFun := fun x => MulOpposite.op ⟨0, 0, 0, 0, 0, x.c33, x.d33⟩
      map_add' := fun _ _ => congrArg MulOpposite.op (by apply Alg7.ext <;> simp)
      map_smul' := fun _ _ => congrArg MulOpposite.op (by apply Alg7.ext <;> simp) }

private def p3Proj : AObj ⟶ P3Obj :=
  ModuleCat.ofHom
    { toFun := fun a => ⟨(MulOpposite.unop a).x33, (MulOpposite.unop a).y33⟩
      map_add' := fun _ _ => by apply P3Mod.ext <;> simp
      map_smul' := fun _ _ => by apply P3Mod.ext <;> simp }

private instance : Projective P1Obj :=
  projective_of_retract p1Incl p1Proj (by ext x; apply P1Mod.ext <;> rfl)

private instance : Projective P2Obj :=
  projective_of_retract p2Incl p2Proj (by ext x; apply P2Mod.ext <;> rfl)

private instance : Projective P3Obj :=
  projective_of_retract p3Incl p3Proj (by ext x; apply P3Mod.ext <;> rfl)

/-! ### Three short exact sequences -/

private def f1Hom : P2Obj ⟶ P1Obj :=
  ModuleCat.ofHom
    { toFun := fun x => ⟨0, x.c22, x.c23⟩
      map_add' := fun _ _ => by apply P1Mod.ext <;> simp
      map_smul' := fun _ _ => by apply P1Mod.ext <;> simp }

private def g1Hom : P1Obj ⟶ S1Obj :=
  ModuleCat.ofHom
    { toFun := fun x => ⟨x.c11⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => S1Mod.ext (by simp [mul_comm]) }

private abbrev sc1 : ShortComplex (ModuleCat.{0} Alg7ᵐᵒᵖ) :=
  ShortComplex.mk f1Hom g1Hom (by ext x; rfl)

private lemma sc1_shortExact : sc1.ShortExact :=
  { exact := by
      rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      have hc : x.c11 = 0 := congrArg S1Mod.val hx
      exact ⟨⟨x.c12, x.c13⟩, P1Mod.ext hc.symm rfl rfl⟩
    mono_f := (ModuleCat.mono_iff_injective f1Hom).mpr fun x y h =>
      P2Mod.ext (congrArg P1Mod.c12 h) (congrArg P1Mod.c13 h)
    epi_g := (ModuleCat.epi_iff_surjective g1Hom).mpr fun y => ⟨⟨y.val, 0, 0⟩, rfl⟩ }

private def f2Hom : S3Obj ⟶ P2Obj :=
  ModuleCat.ofHom
    { toFun := fun x => ⟨0, x.val⟩
      map_add' := fun _ _ => by apply P2Mod.ext <;> simp
      map_smul' := fun _ _ => by apply P2Mod.ext <;> simp [mul_comm] }

private def g2Hom : P2Obj ⟶ S2Obj :=
  ModuleCat.ofHom
    { toFun := fun x => ⟨x.c22⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => S2Mod.ext (by simp [mul_comm]) }

private abbrev sc2 : ShortComplex (ModuleCat.{0} Alg7ᵐᵒᵖ) :=
  ShortComplex.mk f2Hom g2Hom (by ext x; rfl)

private lemma sc2_shortExact : sc2.ShortExact :=
  { exact := by
      rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      have hc : x.c22 = 0 := congrArg S2Mod.val hx
      exact ⟨⟨x.c23⟩, P2Mod.ext hc.symm rfl⟩
    mono_f := (ModuleCat.mono_iff_injective f2Hom).mpr fun x y h =>
      S3Mod.ext (congrArg P2Mod.c23 h)
    epi_g := (ModuleCat.epi_iff_surjective g2Hom).mpr fun y => ⟨⟨y.val, 0⟩, rfl⟩ }

private def f3Hom : S3Obj ⟶ P3Obj :=
  ModuleCat.ofHom
    { toFun := fun x => ⟨0, x.val⟩
      map_add' := fun _ _ => by apply P3Mod.ext <;> simp
      map_smul' := fun _ _ => by apply P3Mod.ext <;> simp [mul_comm] }

private def g3Hom : P3Obj ⟶ S3Obj :=
  ModuleCat.ofHom
    { toFun := fun x => ⟨x.c33⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => S3Mod.ext (by simp [mul_comm]) }

private abbrev sc3 : ShortComplex (ModuleCat.{0} Alg7ᵐᵒᵖ) :=
  ShortComplex.mk f3Hom g3Hom (by ext x; rfl)

private lemma sc3_shortExact : sc3.ShortExact :=
  { exact := by
      rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      have hc : x.c33 = 0 := congrArg S3Mod.val hx
      exact ⟨⟨x.d33⟩, P3Mod.ext hc.symm rfl⟩
    mono_f := (ModuleCat.mono_iff_injective f3Hom).mpr fun x y h =>
      S3Mod.ext (congrArg P3Mod.d33 h)
    epi_g := (ModuleCat.epi_iff_surjective g3Hom).mpr fun y => ⟨⟨y.val, 0⟩, rfl⟩ }

/-! ### Projective dimensions of `S1`, `S2`, `S3` -/

private lemma not_projective_S1 : ¬ Projective S1Obj := by
  intro hP
  have : Projective S1Obj := hP
  have : Epi g1Hom := sc1_shortExact.epi_g
  let s : S1Obj ⟶ P1Obj := Projective.factorThru (𝟙 S1Obj) g1Hom
  have hs : s ≫ g1Hom = 𝟙 S1Obj := Projective.factorThru_comp _ _
  have h1 : (s ⟨1⟩).c11 = 1 :=
    congrArg S1Mod.val (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hs) ⟨1⟩)
  have hzero : MulOpposite.op alg7_e12 • (⟨1⟩ : S1Mod) = 0 := S1Mod.ext (by
    change alg7_e12.x11 * 1 = 0; norm_num [alg7_e12])
  have hmap := map_smul s.hom (MulOpposite.op alg7_e12) ⟨1⟩
  rw [hzero, map_zero] at hmap
  have h2 := congrArg P1Mod.c12 hmap
  change 0 = (s ⟨1⟩).c11 * 1 + (s ⟨1⟩).c12 * 0 at h2
  linarith

private lemma not_projective_S3 : ¬ Projective S3Obj := by
  intro hP
  have : Projective S3Obj := hP
  have : Epi g3Hom := sc3_shortExact.epi_g
  let s : S3Obj ⟶ P3Obj := Projective.factorThru (𝟙 S3Obj) g3Hom
  have hs : s ≫ g3Hom = 𝟙 S3Obj := Projective.factorThru_comp _ _
  have h1 : (s ⟨1⟩).c33 = 1 :=
    congrArg S3Mod.val (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hs) ⟨1⟩)
  have hzero : MulOpposite.op alg7_eps • (⟨1⟩ : S3Mod) = 0 := S3Mod.ext (by
    change alg7_eps.x33 * 1 = 0; norm_num [alg7_eps])
  have hmap := map_smul s.hom (MulOpposite.op alg7_eps) ⟨1⟩
  rw [hzero, map_zero] at hmap
  have h2 := congrArg P3Mod.d33 hmap
  change 0 = (s ⟨1⟩).c33 * 1 + (s ⟨1⟩).d33 * 0 at h2
  linarith

private lemma pd_S1_eq_one : projectiveDimension S1Obj = (1 : ℕ) := by
  have hle : HasProjectiveDimensionLE S1Obj 1 :=
    sc1_shortExact.hasProjectiveDimensionLT_X₃ 1 inferInstance inferInstance
  have hnot0 : ¬ HasProjectiveDimensionLT S1Obj 1 := by
    rw [← projective_iff_hasProjectiveDimensionLT_one]
    exact not_projective_S1
  have h1 : projectiveDimension S1Obj ≤ (1 : ℕ) := (projectiveDimension_le_iff S1Obj 1).mpr hle
  have h2 : ¬ projectiveDimension S1Obj < (1 : ℕ) := by
    rw [projectiveDimension_lt_iff]
    exact hnot0
  exact le_antisymm h1 (not_lt.mp h2)

private lemma not_hasPD_S3 (n : ℕ) : ¬ HasProjectiveDimensionLT S3Obj (n + 1) := by
  induction n with
  | zero =>
    rw [← projective_iff_hasProjectiveDimensionLT_one]
    exact not_projective_S3
  | succ n ih =>
    rw [sc3_shortExact.hasProjectiveDimensionLT_X₃_iff n inferInstance]
    exact ih

private lemma pd_S3_not_le_one : ¬ projectiveDimension S3Obj ≤ (1 : ℕ) := by
  rw [projectiveDimension_le_iff]
  exact not_hasPD_S3 1

private lemma pd_S2_not_le_one : ¬ projectiveDimension S2Obj ≤ (1 : ℕ) := by
  rw [projectiveDimension_le_iff]
  change ¬ HasProjectiveDimensionLT S2Obj 2
  rw [sc2_shortExact.hasProjectiveDimensionLT_X₃_iff 0 inferInstance]
  exact not_hasPD_S3 0

/-! ### `S1Obj` is 1-regular -/

private lemma ext0_S1_subsingleton : Subsingleton (Ext.{0} S1Obj AObj 0) := by
  refine ⟨fun x y => ?_⟩
  apply Ext.addEquiv₀.injective
  ext s
  have hzero_hom : ∀ φ : S1Obj ⟶ AObj, φ ⟨1⟩ = 0 := by
    intro φ
    set z : Alg7 := MulOpposite.unop (φ ⟨1⟩)
    have h_e1 : MulOpposite.op alg7_e1 • (⟨1⟩ : S1Mod) = ⟨1⟩ := S1Mod.ext (by
      change alg7_e1.x11 * 1 = 1; norm_num [alg7_e1])
    have h_e12 : MulOpposite.op alg7_e12 • (⟨1⟩ : S1Mod) = 0 := S1Mod.ext (by
      change alg7_e12.x11 * 1 = 0; norm_num [alg7_e12])
    have hm1 := map_smul φ.hom (MulOpposite.op alg7_e1) ⟨1⟩
    rw [h_e1] at hm1
    have hz1 : z * alg7_e1 = z := by
      have := congrArg MulOpposite.unop hm1
      simpa [z] using this.symm
    have hm12 := map_smul φ.hom (MulOpposite.op alg7_e12) ⟨1⟩
    rw [h_e12, map_zero] at hm12
    have hz12 : z * alg7_e12 = 0 := by
      have := congrArg MulOpposite.unop hm12
      simpa [z] using this.symm
    have hx11 : z.x11 = 0 := by
      have := congrArg Alg7.x12 hz12
      simp [alg7_e12] at this
      exact this
    have hz0 : z = 0 := by
      have h12 := congrArg Alg7.x12 hz1
      have h13 := congrArg Alg7.x13 hz1
      have h22 := congrArg Alg7.x22 hz1
      have h23 := congrArg Alg7.x23 hz1
      have h33 := congrArg Alg7.x33 hz1
      have hy := congrArg Alg7.y33 hz1
      simp [alg7_e1] at h12 h13 h22 h23 h33 hy
      apply Alg7.ext <;> simp <;> linarith
    exact MulOpposite.unop_injective hz0
  have hs : s = MulOpposite.op (algebraMap ℚ Alg7 s.val) • (⟨1⟩ : S1Mod) := S1Mod.ext (by
    change s.val = s.val * 1; ring)
  rw [hs, map_smul, map_smul, hzero_hom, hzero_hom]

private lemma ext1_S1_simple :
    @IsSimpleModule Alg7 _ (Ext.{0} S1Obj AObj 1) _ (extLeftModule S1Obj 1) := by
  let _ : Module Alg7 (Ext.{0} S1Obj AObj 1) := extLeftModule S1Obj 1
  let δ : (P2Obj ⟶ AObj) → Ext.{0} S1Obj AObj 1 :=
    fun φ => sc1_shortExact.extClass.comp (Ext.mk₀ φ) rfl
  have hδ_ne : δ p2Incl ≠ 0 := by
    intro h0
    obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ sc1_shortExact AObj (Ext.mk₀ p2Incl) rfl h0
    obtain ⟨ψ, rfl⟩ := Ext.addEquiv₀.symm.surjective x₂
    have hcomp : f1Hom ≫ ψ = p2Incl := by
      apply Ext.addEquiv₀.symm.injective
      change Ext.mk₀ (f1Hom ≫ ψ) = Ext.mk₀ p2Incl
      rw [← Ext.mk₀_comp_mk₀]
      exact hx₂
    set w : Alg7 := MulOpposite.unop (ψ ⟨1, 0, 0⟩)
    have he12 : MulOpposite.op alg7_e12 • (⟨1, 0, 0⟩ : P1Mod) = ⟨0, 1, 0⟩ := by
      apply P1Mod.ext <;> simp [alg7_e12]
    have hval : ψ ⟨0, 1, 0⟩ = p2Incl ⟨1, 0⟩ :=
      LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hcomp) ⟨1, 0⟩
    have hm12 := map_smul ψ.hom (MulOpposite.op alg7_e12) ⟨1, 0, 0⟩
    rw [he12, hval] at hm12
    have hwe : MulOpposite.unop (p2Incl ⟨1, 0⟩) = w * alg7_e12 := by
      have := congrArg MulOpposite.unop hm12
      simpa [w] using this
    have hcontra := congrArg Alg7.x22 hwe
    simp [p2Incl, alg7_e12] at hcontra
  have hspan : ∀ x : Ext.{0} S1Obj AObj 1, ∃ c : ℚ, x = algebraMap ℚ Alg7 c • δ p2Incl := by
    intro x
    have hx0 : (Ext.mk₀ sc1.g).comp x (zero_add 1) = 0 :=
      Ext.eq_zero_of_hasProjectiveDimensionLT _ 1 (le_refl 1)
    obtain ⟨x₁, rfl⟩ := Ext.contravariant_sequence_exact₃ sc1_shortExact AObj x hx0 (n₀ := 0) (add_zero 1)
    obtain ⟨φ, rfl⟩ := Ext.addEquiv₀.symm.surjective x₁
    set u : Alg7 := MulOpposite.unop (φ ⟨1, 0⟩)
    let ψ : P1Obj ⟶ AObj :=
      ModuleCat.ofHom
        { toFun := fun p => MulOpposite.op ⟨u.x12 * p.c11, u.x12 * p.c12, u.x12 * p.c13, 0, 0, 0, 0⟩
          map_add' := fun _ _ => congrArg MulOpposite.op (by apply Alg7.ext <;> simp <;> ring)
          map_smul' := fun _ _ => congrArg MulOpposite.op (by apply Alg7.ext <;> simp <;> ring) }
    have hdecomp : φ = f1Hom ≫ ψ + p2Incl ≫ leftMulEnd (algebraMap ℚ Alg7 u.x22) := by
      ext p
      have hp : p = MulOpposite.op (⟨0, 0, 0, p.c22, p.c23, 0, 0⟩ : Alg7) • (⟨1, 0⟩ : P2Mod) := by
        apply P2Mod.ext <;> simp
      have hgen : φ p = MulOpposite.op (u * (⟨0, 0, 0, p.c22, p.c23, 0, 0⟩ : Alg7)) := by
        conv_lhs => rw [hp]
        rw [map_smul]
        rfl
      change φ p = (f1Hom ≫ ψ) p + (p2Incl ≫ leftMulEnd (algebraMap ℚ Alg7 u.x22)) p
      rw [hgen]
      apply MulOpposite.unop_injective
      apply Alg7.ext <;> simp [f1Hom, ψ, p2Incl, leftMulEnd]
    refine ⟨u.x22, ?_⟩
    change sc1_shortExact.extClass.comp (Ext.mk₀ φ) rfl =
      (sc1_shortExact.extClass.comp (Ext.mk₀ p2Incl) rfl).comp
        (Ext.mk₀ (leftMulEnd (algebraMap ℚ Alg7 u.x22))) (add_zero 1)
    rw [hdecomp, Ext.mk₀_add, Ext.comp_add]
    have hkill : sc1_shortExact.extClass.comp (Ext.mk₀ (f1Hom ≫ ψ)) rfl = 0 := by
      rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero]
      have h0 : sc1_shortExact.extClass.comp (Ext.mk₀ sc1.f) (add_zero 1) = 0 :=
        sc1_shortExact.extClass_comp
      change (sc1_shortExact.extClass.comp (Ext.mk₀ sc1.f) (add_zero 1)).comp (Ext.mk₀ ψ) rfl = 0
      rw [h0, Ext.zero_comp]
    rw [hkill, zero_add, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_third_deg_zero]
  exact
    { exists_pair_ne := ⟨⊥, ⊤, fun hbot => by
        have hmem : δ p2Incl ∈ (⊤ : Submodule Alg7 (Ext.{0} S1Obj AObj 1)) := trivial
        rw [← hbot] at hmem
        exact hδ_ne hmem⟩
      eq_bot_or_eq_top := fun N => by
        by_cases hN : N = ⊥
        · exact Or.inl hN
        · right
          rw [eq_top_iff]
          intro y _
          have hex : ∃ x ∈ N, x ≠ 0 := by
            by_contra h
            push Not at h
            apply hN
            ext x
            exact ⟨fun hx => h x hx, fun hx => by rw [hx]; exact N.zero_mem⟩
          rcases hex with ⟨x, hxN, hx0⟩
          obtain ⟨c, rfl⟩ := hspan x
          have hc0 : c ≠ 0 := by
            intro hc
            subst hc
            simp at hx0
          obtain ⟨d, rfl⟩ := hspan y
          have hsmul : algebraMap ℚ Alg7 (d * c⁻¹) • (algebraMap ℚ Alg7 c • δ p2Incl) =
              algebraMap ℚ Alg7 d • δ p2Incl := by
            rw [← mul_smul, ← map_mul]
            congr 2
            field_simp
          rw [← hsmul]
          exact N.smul_mem _ hxN }

private lemma isNRegular_S1 : IsNRegular Alg7 1 S1Obj := by
  refine ⟨pd_S1_eq_one, ?_, ext1_S1_simple⟩
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  exact ext0_S1_subsingleton

/-! ### Classification of simple right `Alg7`-modules and iso transfer -/

private lemma radical_annihilates_simple (S : ModuleCat.{0} Alg7ᵐᵒᵖ)
    (hS : IsSimpleModule Alg7ᵐᵒᵖ S) (j : Alg7)
    (hj1 : j.x11 = 0) (hj2 : j.x22 = 0) (hj3 : j.x33 = 0) (x : S) :
    MulOpposite.op j • x = 0 := by
  let J : Set Alg7 := {a | a.x11 = 0 ∧ a.x22 = 0 ∧ a.x33 = 0}
  have hJ_mul_right : ∀ a ∈ J, ∀ b : Alg7, a * b ∈ J := by
    intro a ha b
    refine ⟨?_, ?_, ?_⟩ <;> simp [ha.1, ha.2.1, ha.2.2]
  have hJ_cube : ∀ a ∈ J, ∀ b ∈ J, ∀ c ∈ J, a * b * c = 0 := by
    intro a ha b hb c hc
    apply Alg7.ext <;> simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2, hc.1, hc.2.1, hc.2.2]
  let N : Submodule Alg7ᵐᵒᵖ S :=
    Submodule.span Alg7ᵐᵒᵖ {y : S | ∃ a ∈ J, ∃ z : S, y = MulOpposite.op a • z}
  have hN_mem : ∀ y ∈ N,
      y ∈ AddSubmonoid.closure {w : S | ∃ a ∈ J, ∃ z : S, w = MulOpposite.op a • z} := by
    intro y hy
    refine Submodule.span_induction (p := fun w _ =>
      w ∈ AddSubmonoid.closure {v : S | ∃ a ∈ J, ∃ z : S, v = MulOpposite.op a • z})
      ?_ ?_ ?_ ?_ hy
    · intro w hw
      exact AddSubmonoid.subset_closure hw
    · exact AddSubmonoid.zero_mem _
    · intro u v _ _ hu hv
      exact AddSubmonoid.add_mem _ hu hv
    · intro r w _ hw
      refine AddSubmonoid.closure_induction (motive := fun v _ =>
        r • v ∈ AddSubmonoid.closure {t : S | ∃ a ∈ J, ∃ z : S, t = MulOpposite.op a • z})
        ?_ ?_ ?_ hw
      · rintro v ⟨a, haJ, z, rfl⟩
        apply AddSubmonoid.subset_closure
        refine ⟨a * MulOpposite.unop r, hJ_mul_right a haJ _, z, ?_⟩
        rw [← mul_smul]
        rfl
      · simp
      · intro u v _ _ hu hv
        rw [smul_add]
        exact AddSubmonoid.add_mem _ hu hv
  have hJ_step : ∀ (T : Set Alg7),
      (∀ t ∈ T, ∀ a ∈ J, a * t = 0) →
      (∀ t ∈ T, ∀ y ∈ N, MulOpposite.op t • y = 0) := by
    intro T hT t ht y hy
    refine AddSubmonoid.closure_induction (motive := fun w _ => MulOpposite.op t • w = 0)
      ?_ ?_ ?_ (hN_mem y hy)
    · rintro w ⟨a, haJ, z, rfl⟩
      rw [← mul_smul]
      change MulOpposite.op (a * t) • z = 0
      rw [hT t ht a haJ]
      simp
    · simp
    · intro u v _ _ hu hv
      rw [smul_add, hu, hv, add_zero]
  have hN_bot : N = ⊥ := by
    rcases hS.eq_bot_or_eq_top N with hbot | htop
    · exact hbot
    · exfalso
      have hstep1 : ∀ a ∈ J, ∀ b ∈ J, ∀ y : S, MulOpposite.op (a * b) • y = 0 := by
        intro a ha b hb y
        have hyN : y ∈ N := by rw [htop]; trivial
        exact hJ_step {t | ∃ a' ∈ J, ∃ b' ∈ J, t = a' * b'}
          (by rintro t ⟨a', ha', b', hb', rfl⟩ c hc
              rw [← mul_assoc]
              exact hJ_cube c hc a' ha' b' hb')
          (a * b) ⟨a, ha, b, hb, rfl⟩ y hyN
      have hstep2 : ∀ b ∈ J, ∀ y : S, MulOpposite.op b • y = 0 := by
        intro b hb y
        have hyN : y ∈ N := by rw [htop]; trivial
        refine AddSubmonoid.closure_induction (motive := fun w _ => MulOpposite.op b • w = 0)
          ?_ ?_ ?_ (hN_mem y hyN)
        · rintro w ⟨a, ha, z, rfl⟩
          rw [← mul_smul]
          exact hstep1 a ha b hb z
        · simp
        · intro u v _ _ hu hv
          rw [smul_add, hu, hv, add_zero]
      have hall : ∀ y : S, y = 0 := by
        intro y
        have hyN : y ∈ N := by rw [htop]; trivial
        refine AddSubmonoid.closure_induction (motive := fun w _ => w = 0)
          ?_ ?_ ?_ (hN_mem y hyN)
        · rintro w ⟨a, ha, z, rfl⟩
          exact hstep2 a ha z
        · rfl
        · intro u v _ _ hu hv
          rw [hu, hv, add_zero]
      have hbot_eq_top : (⊥ : Submodule Alg7ᵐᵒᵖ S) = ⊤ := by
        ext y
        simp [hall y]
      exact hS.bot_ne_top hbot_eq_top
  have hmem : MulOpposite.op j • x ∈ N :=
    Submodule.subset_span ⟨j, ⟨hj1, hj2, hj3⟩, x, rfl⟩
  rw [hN_bot] at hmem
  exact hmem

private lemma alg7_decomp (a : Alg7) :
    ∃ j : Alg7, j.x11 = 0 ∧ j.x22 = 0 ∧ j.x33 = 0 ∧
      a = a.x11 • alg7_e1 + a.x22 • alg7_e2 + a.x33 • alg7_e3 + j := by
  refine ⟨⟨0, a.x12, a.x13, 0, a.x23, 0, a.y33⟩, rfl, rfl, rfl, ?_⟩
  apply Alg7.ext <;> simp [alg7_e1, alg7_e2, alg7_e3]

private lemma simple_iso_of_nonzero_hom {M N : ModuleCat.{0} Alg7ᵐᵒᵖ}
    (hM : IsSimpleModule Alg7ᵐᵒᵖ M) (hN : IsSimpleModule Alg7ᵐᵒᵖ N)
    (f : M ⟶ N) (hf : f ≠ 0) : Nonempty (M ≅ N) := by
  have hker : LinearMap.ker f.hom = ⊥ := by
    rcases hM.eq_bot_or_eq_top (LinearMap.ker f.hom) with hbot | htop
    · exact hbot
    · exfalso
      apply hf
      ext x
      have hx : x ∈ LinearMap.ker f.hom := by rw [htop]; trivial
      exact hx
  have hrange : LinearMap.range f.hom = ⊤ := by
    rcases hN.eq_bot_or_eq_top (LinearMap.range f.hom) with hbot | htop
    · exfalso
      apply hf
      ext x
      have hx : f x ∈ LinearMap.range f.hom := ⟨x, rfl⟩
      rw [hbot] at hx
      exact hx
    · exact htop
  have hbij : Function.Bijective f.hom :=
    ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hrange⟩
  exact ⟨LinearEquiv.toModuleIso (LinearEquiv.ofBijective f.hom hbij)⟩

private lemma classify_simple_Alg7 (S : ModuleCat.{0} Alg7ᵐᵒᵖ) (hS : IsSimpleModule Alg7ᵐᵒᵖ S) :
    Nonempty (S1Obj ≅ S) ∨ Nonempty (S2Obj ≅ S) ∨ Nonempty (S3Obj ≅ S) := by
  have hex : ∃ x : S, x ≠ 0 := by
    by_contra h
    push Not at h
    apply hS.bot_ne_top
    ext x
    simp [h x]
  rcases hex with ⟨x₀, hx₀⟩
  have h1 : alg7_e1 + alg7_e2 + alg7_e3 = 1 := by
    apply Alg7.ext <;> simp [alg7_e1, alg7_e2, alg7_e3]
  have hsum : MulOpposite.op alg7_e1 • x₀ + MulOpposite.op alg7_e2 • x₀ +
      MulOpposite.op alg7_e3 • x₀ = x₀ := by
    rw [← add_smul, ← add_smul]
    change MulOpposite.op (alg7_e1 + alg7_e2 + alg7_e3) • x₀ = x₀
    rw [h1]
    exact one_smul _ _
  have hcases : MulOpposite.op alg7_e1 • x₀ ≠ 0 ∨
      MulOpposite.op alg7_e2 • x₀ ≠ 0 ∨ MulOpposite.op alg7_e3 • x₀ ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨h1', h2', h3'⟩
    rw [h1', h2', h3', add_zero, add_zero] at hsum
    exact hx₀ hsum.symm
  have hsmul_e : ∀ (e : Alg7) (c : ℚ), c • e = algebraMap ℚ Alg7 c * e := fun e c => by
    rw [Algebra.smul_def]
  have hm_gen : ∀ (c : ℚ) (e : Alg7) (y : S),
      MulOpposite.op (algebraMap ℚ Alg7 c * e) • y =
      MulOpposite.op (algebraMap ℚ Alg7 c) • (MulOpposite.op e • y) := by
    intro c e y
    rw [← mul_smul]
    congr 1
    apply MulOpposite.unop_injective
    exact Algebra.commutes c e
  have hcomm_op : ∀ (c : ℚ) (a : Alg7ᵐᵒᵖ),
      MulOpposite.op (algebraMap ℚ Alg7 c) * a = a * MulOpposite.op (algebraMap ℚ Alg7 c) := by
    intro c a
    apply MulOpposite.unop_injective
    exact (Algebra.commutes c (MulOpposite.unop a)).symm
  rcases hcases with hv1 | hv2 | hv3
  · left
    let v : S := MulOpposite.op alg7_e1 • x₀
    have hv_act : ∀ a : Alg7, MulOpposite.op a • v = MulOpposite.op (algebraMap ℚ Alg7 a.x11) • v := by
      intro a
      obtain ⟨j, hj1, hj2, hj3, ha⟩ := alg7_decomp a
      have h11 : alg7_e1 * alg7_e1 = alg7_e1 := by apply Alg7.ext <;> simp [alg7_e1]
      have h12 : alg7_e1 * alg7_e2 = 0 := by apply Alg7.ext <;> simp [alg7_e1, alg7_e2]
      have h13 : alg7_e1 * alg7_e3 = 0 := by apply Alg7.ext <;> simp [alg7_e1, alg7_e3]
      have hve2 : MulOpposite.op alg7_e2 • v = 0 := by
        change MulOpposite.op alg7_e2 • (MulOpposite.op alg7_e1 • x₀) = 0
        rw [← mul_smul]; change MulOpposite.op (alg7_e1 * alg7_e2) • x₀ = 0; rw [h12]; simp
      have hve3 : MulOpposite.op alg7_e3 • v = 0 := by
        change MulOpposite.op alg7_e3 • (MulOpposite.op alg7_e1 • x₀) = 0
        rw [← mul_smul]; change MulOpposite.op (alg7_e1 * alg7_e3) • x₀ = 0; rw [h13]; simp
      have hve1 : MulOpposite.op alg7_e1 • v = v := by
        change MulOpposite.op alg7_e1 • (MulOpposite.op alg7_e1 • x₀) = MulOpposite.op alg7_e1 • x₀
        rw [← mul_smul]; change MulOpposite.op (alg7_e1 * alg7_e1) • x₀ = _; rw [h11]
      conv_lhs => rw [ha]
      change (MulOpposite.op (a.x11 • alg7_e1) + MulOpposite.op (a.x22 • alg7_e2) +
        MulOpposite.op (a.x33 • alg7_e3) + MulOpposite.op j) • v = _
      simp only [add_smul, radical_annihilates_simple S hS j hj1 hj2 hj3 v, add_zero, hsmul_e,
        hm_gen, hve1, hve2, hve3, smul_zero]
    let f : S1Obj ⟶ S := ModuleCat.ofHom
      { toFun := fun s => MulOpposite.op (algebraMap ℚ Alg7 s.val) • v
        map_add' := fun s t => by
          change MulOpposite.op (algebraMap ℚ Alg7 (s.val + t.val)) • v = _
          rw [map_add, MulOpposite.op_add, add_smul]
        map_smul' := fun a s => by
          change MulOpposite.op (algebraMap ℚ Alg7 ((MulOpposite.unop a).x11 * s.val)) • v =
            a • (MulOpposite.op (algebraMap ℚ Alg7 s.val) • v)
          rw [map_mul, MulOpposite.op_mul, mul_smul, ← hv_act (MulOpposite.unop a),
            MulOpposite.op_unop, ← mul_smul, hcomm_op, mul_smul] }
    have hf : f ≠ 0 := by
      intro h0
      have h := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp h0) ⟨1⟩
      change MulOpposite.op (algebraMap ℚ Alg7 1) • v = 0 at h
      simp at h
      exact hv1 h
    exact simple_iso_of_nonzero_hom isSimple_S1 hS f hf
  · right; left
    let v : S := MulOpposite.op alg7_e2 • x₀
    have hv_act : ∀ a : Alg7, MulOpposite.op a • v = MulOpposite.op (algebraMap ℚ Alg7 a.x22) • v := by
      intro a
      obtain ⟨j, hj1, hj2, hj3, ha⟩ := alg7_decomp a
      have h22 : alg7_e2 * alg7_e2 = alg7_e2 := by apply Alg7.ext <;> simp [alg7_e2]
      have h21 : alg7_e2 * alg7_e1 = 0 := by apply Alg7.ext <;> simp [alg7_e1, alg7_e2]
      have h23 : alg7_e2 * alg7_e3 = 0 := by apply Alg7.ext <;> simp [alg7_e2, alg7_e3]
      have hve1 : MulOpposite.op alg7_e1 • v = 0 := by
        change MulOpposite.op alg7_e1 • (MulOpposite.op alg7_e2 • x₀) = 0
        rw [← mul_smul]; change MulOpposite.op (alg7_e2 * alg7_e1) • x₀ = 0; rw [h21]; simp
      have hve3 : MulOpposite.op alg7_e3 • v = 0 := by
        change MulOpposite.op alg7_e3 • (MulOpposite.op alg7_e2 • x₀) = 0
        rw [← mul_smul]; change MulOpposite.op (alg7_e2 * alg7_e3) • x₀ = 0; rw [h23]; simp
      have hve2 : MulOpposite.op alg7_e2 • v = v := by
        change MulOpposite.op alg7_e2 • (MulOpposite.op alg7_e2 • x₀) = MulOpposite.op alg7_e2 • x₀
        rw [← mul_smul]; change MulOpposite.op (alg7_e2 * alg7_e2) • x₀ = _; rw [h22]
      conv_lhs => rw [ha]
      change (MulOpposite.op (a.x11 • alg7_e1) + MulOpposite.op (a.x22 • alg7_e2) +
        MulOpposite.op (a.x33 • alg7_e3) + MulOpposite.op j) • v = _
      simp only [add_smul, radical_annihilates_simple S hS j hj1 hj2 hj3 v, add_zero, hsmul_e,
        hm_gen, hve1, hve2, hve3, smul_zero, zero_add]
    let f : S2Obj ⟶ S := ModuleCat.ofHom
      { toFun := fun s => MulOpposite.op (algebraMap ℚ Alg7 s.val) • v
        map_add' := fun s t => by
          change MulOpposite.op (algebraMap ℚ Alg7 (s.val + t.val)) • v = _
          rw [map_add, MulOpposite.op_add, add_smul]
        map_smul' := fun a s => by
          change MulOpposite.op (algebraMap ℚ Alg7 ((MulOpposite.unop a).x22 * s.val)) • v =
            a • (MulOpposite.op (algebraMap ℚ Alg7 s.val) • v)
          rw [map_mul, MulOpposite.op_mul, mul_smul, ← hv_act (MulOpposite.unop a),
            MulOpposite.op_unop, ← mul_smul, hcomm_op, mul_smul] }
    have hf : f ≠ 0 := by
      intro h0
      have h := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp h0) ⟨1⟩
      change MulOpposite.op (algebraMap ℚ Alg7 1) • v = 0 at h
      simp at h
      exact hv2 h
    exact simple_iso_of_nonzero_hom isSimple_S2 hS f hf
  · right; right
    let v : S := MulOpposite.op alg7_e3 • x₀
    have hv_act : ∀ a : Alg7, MulOpposite.op a • v = MulOpposite.op (algebraMap ℚ Alg7 a.x33) • v := by
      intro a
      obtain ⟨j, hj1, hj2, hj3, ha⟩ := alg7_decomp a
      have h33 : alg7_e3 * alg7_e3 = alg7_e3 := by apply Alg7.ext <;> simp [alg7_e3]
      have h31 : alg7_e3 * alg7_e1 = 0 := by apply Alg7.ext <;> simp [alg7_e1, alg7_e3]
      have h32 : alg7_e3 * alg7_e2 = 0 := by apply Alg7.ext <;> simp [alg7_e2, alg7_e3]
      have hve1 : MulOpposite.op alg7_e1 • v = 0 := by
        change MulOpposite.op alg7_e1 • (MulOpposite.op alg7_e3 • x₀) = 0
        rw [← mul_smul]; change MulOpposite.op (alg7_e3 * alg7_e1) • x₀ = 0; rw [h31]; simp
      have hve2 : MulOpposite.op alg7_e2 • v = 0 := by
        change MulOpposite.op alg7_e2 • (MulOpposite.op alg7_e3 • x₀) = 0
        rw [← mul_smul]; change MulOpposite.op (alg7_e3 * alg7_e2) • x₀ = 0; rw [h32]; simp
      have hve3 : MulOpposite.op alg7_e3 • v = v := by
        change MulOpposite.op alg7_e3 • (MulOpposite.op alg7_e3 • x₀) = MulOpposite.op alg7_e3 • x₀
        rw [← mul_smul]; change MulOpposite.op (alg7_e3 * alg7_e3) • x₀ = _; rw [h33]
      conv_lhs => rw [ha]
      change (MulOpposite.op (a.x11 • alg7_e1) + MulOpposite.op (a.x22 • alg7_e2) +
        MulOpposite.op (a.x33 • alg7_e3) + MulOpposite.op j) • v = _
      simp only [add_smul, radical_annihilates_simple S hS j hj1 hj2 hj3 v, add_zero, hsmul_e,
        hm_gen, hve1, hve2, hve3, smul_zero, zero_add]
    let f : S3Obj ⟶ S := ModuleCat.ofHom
      { toFun := fun s => MulOpposite.op (algebraMap ℚ Alg7 s.val) • v
        map_add' := fun s t => by
          change MulOpposite.op (algebraMap ℚ Alg7 (s.val + t.val)) • v = _
          rw [map_add, MulOpposite.op_add, add_smul]
        map_smul' := fun a s => by
          change MulOpposite.op (algebraMap ℚ Alg7 ((MulOpposite.unop a).x33 * s.val)) • v =
            a • (MulOpposite.op (algebraMap ℚ Alg7 s.val) • v)
          rw [map_mul, MulOpposite.op_mul, mul_smul, ← hv_act (MulOpposite.unop a),
            MulOpposite.op_unop, ← mul_smul, hcomm_op, mul_smul] }
    have hf : f ≠ 0 := by
      intro h0
      have h := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp h0) ⟨1⟩
      change MulOpposite.op (algebraMap ℚ Alg7 1) • v = 0 at h
      simp at h
      exact hv3 h
    exact simple_iso_of_nonzero_hom isSimple_S3 hS f hf

private lemma isNRegular_of_iso {A : Type} [Ring A] {n : ℕ}
    {S S' : ModuleCat.{0} Aᵐᵒᵖ} (e : S ≅ S') (h : IsNRegular A n S) :
    IsNRegular A n S' := by
  rcases h with ⟨hpd, hvan, hsimp⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← projectiveDimension_eq_of_iso e, hpd]
  · intro i hi
    have : Subsingleton (Ext.{0} S (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) i) := hvan i hi
    refine ⟨fun x y => ?_⟩
    have hxy : (Ext.mk₀ e.hom).comp x (zero_add i) = (Ext.mk₀ e.hom).comp y (zero_add i) :=
      Subsingleton.elim _ _
    have hl : ∀ z : Ext.{0} S' (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) i,
        (Ext.mk₀ e.inv).comp ((Ext.mk₀ e.hom).comp z (zero_add i)) (zero_add i) = z := by
      intro z
      rw [← Ext.comp_assoc_of_second_deg_zero (a₁₃ := i) (h₁₃ := zero_add i),
        Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.mk₀_id_comp]
    rw [← hl x, ← hl y, hxy]
  · let _ : Module A (Ext.{0} S (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) n) := extLeftModule S n
    let _ : Module A (Ext.{0} S' (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) n) := extLeftModule S' n
    let eqv : Ext.{0} S (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) n ≃ₗ[A]
        Ext.{0} S' (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) n :=
      { toFun := fun x => (Ext.mk₀ e.inv).comp x (zero_add n)
        invFun := fun y => (Ext.mk₀ e.hom).comp y (zero_add n)
        left_inv := fun x => by
          dsimp only
          rw [← Ext.comp_assoc_of_second_deg_zero (a₁₃ := n) (h₁₃ := zero_add n),
            Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.mk₀_id_comp]
        right_inv := fun y => by
          dsimp only
          rw [← Ext.comp_assoc_of_second_deg_zero (a₁₃ := n) (h₁₃ := zero_add n),
            Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.mk₀_id_comp]
        map_add' := fun x y => Ext.comp_add _ _ _ _
        map_smul' := fun r x => by
          change (Ext.mk₀ e.inv).comp (x.comp (Ext.mk₀ (leftMulEnd r)) (add_zero n)) (zero_add n) =
            ((Ext.mk₀ e.inv).comp x (zero_add n)).comp (Ext.mk₀ (leftMulEnd r)) (add_zero n)
          rw [Ext.comp_assoc_of_third_deg_zero] }
    have hord : IsSimpleOrder (Submodule A (Ext.{0} S' (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) n)) :=
      (Submodule.orderIsoMapComap eqv).isSimpleOrder_iff.mp hsimp.toIsSimpleOrder
    exact { toIsSimpleOrder := hord }

end OMA.S_mo_310471

theorem OMA.solution : type_of% @OMA.S_mo_310471.main := by
  open OMA.S_mo_310471 in
  intro h
  have hgl := h ℚ Alg7 1 (by norm_num) alg7_isConnected
    ⟨S1Obj, isSimple_S1, pd_S1_eq_one⟩
    (fun S hS hpd => by
      rcases classify_simple_Alg7 S hS with h1 | h2 | h3
      · obtain ⟨e⟩ := h1
        exact isNRegular_of_iso e isNRegular_S1
      · obtain ⟨e⟩ := h2
        exfalso
        rw [← CategoryTheory.projectiveDimension_eq_of_iso e] at hpd
        exact pd_S2_not_le_one (le_of_eq hpd)
      · obtain ⟨e⟩ := h3
        exfalso
        rw [← CategoryTheory.projectiveDimension_eq_of_iso e] at hpd
        exact pd_S3_not_le_one (le_of_eq hpd))
    S3Obj
  exact pd_S3_not_le_one hgl
