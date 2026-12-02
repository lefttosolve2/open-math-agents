import OMAStatements.S_mo_298623
import Mathlib

namespace OMA.S_mo_298623

private structure GF2 where
  val : Bool
  deriving DecidableEq

private instance : Fintype GF2 :=
  Fintype.ofEquiv Bool
    { toFun := GF2.mk
      invFun := GF2.val
      left_inv := fun _ => rfl
      right_inv := fun x => by cases x; rfl }

private lemma GF2.card_eq : Fintype.card GF2 = 2 := by
  have h : Fintype.card GF2 = Fintype.card Bool :=
    Fintype.card_congr
      { toFun := GF2.val
        invFun := GF2.mk
        left_inv := fun x => by cases x; rfl
        right_inv := fun _ => rfl }
  rw [h, Fintype.card_bool]

private instance : Zero GF2 := ⟨⟨false⟩⟩
private instance : One GF2 := ⟨⟨true⟩⟩
private instance : Add GF2 := ⟨fun a b => ⟨xor a.val b.val⟩⟩
private instance : Neg GF2 := ⟨id⟩
private instance : Sub GF2 := ⟨fun a b => ⟨xor a.val b.val⟩⟩
private instance : Mul GF2 := ⟨fun a b => ⟨a.val && b.val⟩⟩

private instance : CommRing GF2 where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  sub := (· - ·)
  mul := (· * ·)
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by rintro ⟨a⟩; cases a <;> rfl
  add_zero := by rintro ⟨a⟩; cases a <;> rfl
  add_comm := by rintro ⟨a⟩ ⟨b⟩; cases a <;> cases b <;> rfl
  neg_add_cancel := by rintro ⟨a⟩; cases a <;> rfl
  sub_eq_add_neg _ _ := rfl
  mul_assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by rintro ⟨a⟩; cases a <;> rfl
  mul_one := by rintro ⟨a⟩; cases a <;> rfl
  zero_mul := by rintro ⟨a⟩; cases a <;> rfl
  mul_zero := by rintro ⟨a⟩; cases a <;> rfl
  left_distrib := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  right_distrib := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by rintro ⟨a⟩ ⟨b⟩; cases a <;> cases b <;> rfl

private lemma GF2.add_self (x : GF2) : x + x = 0 := by
  cases x with | mk v => cases v <;> rfl

private structure F64 where
  b0 : GF2
  b1 : GF2
  b2 : GF2
  b3 : GF2
  b4 : GF2
  b5 : GF2
  deriving DecidableEq

private lemma F64.ext {x y : F64}
    (h0 : x.b0 = y.b0) (h1 : x.b1 = y.b1) (h2 : x.b2 = y.b2)
    (h3 : x.b3 = y.b3) (h4 : x.b4 = y.b4) (h5 : x.b5 = y.b5) : x = y := by
  cases x; cases y; congr

private lemma F64.forall_bool (P : F64 → Prop)
    (h : ∀ b0 b1 b2 b3 b4 b5 : Bool, P ⟨⟨b0⟩, ⟨b1⟩, ⟨b2⟩, ⟨b3⟩, ⟨b4⟩, ⟨b5⟩⟩) :
    ∀ x : F64, P x := by
  rintro ⟨⟨b0⟩, ⟨b1⟩, ⟨b2⟩, ⟨b3⟩, ⟨b4⟩, ⟨b5⟩⟩
  exact h b0 b1 b2 b3 b4 b5

private def F64.equivTuple :
    F64 ≃ GF2 × GF2 × GF2 × GF2 × GF2 × GF2 where
  toFun x := (x.b0, x.b1, x.b2, x.b3, x.b4, x.b5)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv x := by cases x; rfl
  right_inv t := by rcases t with ⟨_, _, _, _, _, _⟩; rfl

private instance : Fintype F64 := Fintype.ofEquiv _ F64.equivTuple.symm

private lemma F64.card_eq : Fintype.card F64 = 64 := by
  rw [Fintype.card_congr F64.equivTuple]
  simp [Fintype.card_prod, GF2.card_eq]

private def F64.zeroVal : F64 := ⟨0, 0, 0, 0, 0, 0⟩
private def F64.oneVal : F64 := ⟨1, 0, 0, 0, 0, 0⟩
private def F64.addVal (a b : F64) : F64 :=
  ⟨a.b0 + b.b0, a.b1 + b.b1, a.b2 + b.b2, a.b3 + b.b3, a.b4 + b.b4, a.b5 + b.b5⟩
private def F64.mulVal (a b : F64) : F64 :=
  { b0 := a.b0 * b.b0 + a.b1 * b.b5 + a.b2 * b.b4 + a.b3 * b.b3 + a.b4 * b.b2 + a.b5 * b.b1
    b1 := a.b0 * b.b1 + a.b1 * b.b0 + a.b1 * b.b5 + a.b2 * b.b4 + a.b2 * b.b5 +
          a.b3 * b.b3 + a.b3 * b.b4 + a.b4 * b.b2 + a.b4 * b.b3 + a.b5 * b.b1 + a.b5 * b.b2
    b2 := a.b0 * b.b2 + a.b1 * b.b1 + a.b2 * b.b0 + a.b2 * b.b5 + a.b3 * b.b4 +
          a.b3 * b.b5 + a.b4 * b.b3 + a.b4 * b.b4 + a.b5 * b.b2 + a.b5 * b.b3
    b3 := a.b0 * b.b3 + a.b1 * b.b2 + a.b2 * b.b1 + a.b3 * b.b0 + a.b3 * b.b5 +
          a.b4 * b.b4 + a.b4 * b.b5 + a.b5 * b.b3 + a.b5 * b.b4
    b4 := a.b0 * b.b4 + a.b1 * b.b3 + a.b2 * b.b2 + a.b3 * b.b1 + a.b4 * b.b0 +
          a.b4 * b.b5 + a.b5 * b.b4 + a.b5 * b.b5
    b5 := a.b0 * b.b5 + a.b1 * b.b4 + a.b2 * b.b3 + a.b3 * b.b2 + a.b4 * b.b1 +
          a.b5 * b.b0 + a.b5 * b.b5 }

private instance : Zero F64 := ⟨F64.zeroVal⟩
private instance : One F64 := ⟨F64.oneVal⟩
private instance : Add F64 := ⟨F64.addVal⟩
private instance : Neg F64 := ⟨id⟩
private instance : Sub F64 := ⟨F64.addVal⟩
private instance : Mul F64 := ⟨F64.mulVal⟩

private lemma F64.add_assoc_aux (a b c : F64) : F64.addVal (F64.addVal a b) c = F64.addVal a (F64.addVal b c) := by
  apply F64.ext <;> dsimp [F64.addVal] <;> ring

private lemma F64.mul_assoc_aux (a b c : F64) : F64.mulVal (F64.mulVal a b) c = F64.mulVal a (F64.mulVal b c) := by
  apply F64.ext <;> dsimp [F64.mulVal] <;> ring

private lemma F64.left_distrib_aux (a b c : F64) :
    F64.mulVal a (F64.addVal b c) = F64.addVal (F64.mulVal a b) (F64.mulVal a c) := by
  apply F64.ext <;> dsimp [F64.mulVal, F64.addVal] <;> ring

private lemma F64.right_distrib_aux (a b c : F64) :
    F64.mulVal (F64.addVal a b) c = F64.addVal (F64.mulVal a c) (F64.mulVal b c) := by
  apply F64.ext <;> dsimp [F64.mulVal, F64.addVal] <;> ring

private lemma F64.mul_comm_aux (a b : F64) : F64.mulVal a b = F64.mulVal b a := by
  apply F64.ext <;> dsimp [F64.mulVal] <;> ring

private lemma F64.one_mul_aux (a : F64) : F64.mulVal F64.oneVal a = a := by
  apply F64.ext <;> dsimp [F64.mulVal, F64.oneVal] <;> ring

private lemma F64.mul_one_aux (a : F64) : F64.mulVal a F64.oneVal = a := by
  apply F64.ext <;> dsimp [F64.mulVal, F64.oneVal] <;> ring

private lemma F64.zero_mul_aux (a : F64) : F64.mulVal F64.zeroVal a = F64.zeroVal := by
  apply F64.ext <;> dsimp [F64.mulVal, F64.zeroVal] <;> ring

private lemma F64.mul_zero_aux (a : F64) : F64.mulVal a F64.zeroVal = F64.zeroVal := by
  apply F64.ext <;> dsimp [F64.mulVal, F64.zeroVal] <;> ring

private instance : CommRing F64 where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  sub := (· - ·)
  mul := (· * ·)
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := F64.add_assoc_aux
  zero_add a := by apply F64.ext <;> exact zero_add _
  add_zero a := by apply F64.ext <;> exact add_zero _
  add_comm a b := by apply F64.ext <;> exact add_comm _ _
  neg_add_cancel a := by apply F64.ext <;> exact GF2.add_self _
  sub_eq_add_neg _ _ := rfl
  mul_assoc := F64.mul_assoc_aux
  one_mul := F64.one_mul_aux
  mul_one := F64.mul_one_aux
  zero_mul := F64.zero_mul_aux
  mul_zero := F64.mul_zero_aux
  left_distrib := F64.left_distrib_aux
  right_distrib := F64.right_distrib_aux
  mul_comm := F64.mul_comm_aux

private lemma F64.add_self (x : F64) : x + x = 0 := by
  cases x; apply F64.ext <;> exact GF2.add_self _

private lemma F64.sq_add (x y : F64) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h : (x + y) ^ 2 = x ^ 2 + (x * y + x * y) + y ^ 2 := by ring
  rw [h, F64.add_self, add_zero]

private lemma F64.pow_four_add (x y : F64) : (x + y) ^ 4 = x ^ 4 + y ^ 4 := by
  have h1 : (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 := by ring
  rw [h1, F64.sq_add, F64.sq_add]
  ring

private lemma F64.pow_sixteen_add (x y : F64) : (x + y) ^ 16 = x ^ 16 + y ^ 16 := by
  have h1 : (x + y) ^ 16 = ((x + y) ^ 4) ^ 4 := by ring
  rw [h1, F64.pow_four_add, F64.pow_four_add]
  ring

private def F64.bmul (a b : F64) : F64 :=
  { b0 := ⟨xor (xor (xor (xor (xor (a.b0.val && b.b0.val) (a.b1.val && b.b5.val))
          (a.b2.val && b.b4.val)) (a.b3.val && b.b3.val)) (a.b4.val && b.b2.val))
          (a.b5.val && b.b1.val)⟩
    b1 := ⟨xor (xor (xor (xor (xor (xor (xor (xor (xor (xor
          (a.b0.val && b.b1.val) (a.b1.val && b.b0.val)) (a.b1.val && b.b5.val))
          (a.b2.val && b.b4.val)) (a.b2.val && b.b5.val)) (a.b3.val && b.b3.val))
          (a.b3.val && b.b4.val)) (a.b4.val && b.b2.val)) (a.b4.val && b.b3.val))
          (a.b5.val && b.b1.val)) (a.b5.val && b.b2.val)⟩
    b2 := ⟨xor (xor (xor (xor (xor (xor (xor (xor (xor
          (a.b0.val && b.b2.val) (a.b1.val && b.b1.val)) (a.b2.val && b.b0.val))
          (a.b2.val && b.b5.val)) (a.b3.val && b.b4.val)) (a.b3.val && b.b5.val))
          (a.b4.val && b.b3.val)) (a.b4.val && b.b4.val)) (a.b5.val && b.b2.val))
          (a.b5.val && b.b3.val)⟩
    b3 := ⟨xor (xor (xor (xor (xor (xor (xor (xor
          (a.b0.val && b.b3.val) (a.b1.val && b.b2.val)) (a.b2.val && b.b1.val))
          (a.b3.val && b.b0.val)) (a.b3.val && b.b5.val)) (a.b4.val && b.b4.val))
          (a.b4.val && b.b5.val)) (a.b5.val && b.b3.val)) (a.b5.val && b.b4.val)⟩
    b4 := ⟨xor (xor (xor (xor (xor (xor (xor
          (a.b0.val && b.b4.val) (a.b1.val && b.b3.val)) (a.b2.val && b.b2.val))
          (a.b3.val && b.b1.val)) (a.b4.val && b.b0.val)) (a.b4.val && b.b5.val))
          (a.b5.val && b.b4.val)) (a.b5.val && b.b5.val)⟩
    b5 := ⟨xor (xor (xor (xor (xor (xor
          (a.b0.val && b.b5.val) (a.b1.val && b.b4.val)) (a.b2.val && b.b3.val))
          (a.b3.val && b.b2.val)) (a.b4.val && b.b1.val)) (a.b5.val && b.b0.val))
          (a.b5.val && b.b5.val)⟩ }

private lemma F64.bmul_eq (a b : F64) : F64.bmul a b = a * b := by
  apply F64.ext <;> rfl

private def F64.sq (x : F64) : F64 := F64.bmul x x
private def F64.p4 (x : F64) : F64 :=
  let x2 := F64.bmul x x
  F64.bmul x2 x2
private def F64.p5 (x : F64) : F64 := F64.bmul x (F64.p4 x)
private def F64.p4Lin (x : F64) : F64 :=
  { b0 := ⟨xor (xor (x.b0.val) x.b3.val) x.b4.val⟩
    b1 := ⟨x.b4.val⟩
    b2 := ⟨xor (xor (x.b2.val) x.b3.val) x.b5.val⟩
    b3 := ⟨xor (x.b2.val) x.b5.val⟩
    b4 := ⟨xor (xor (x.b1.val) x.b4.val) x.b5.val⟩
    b5 := ⟨x.b5.val⟩ }

private def F64.p16Lin (x : F64) : F64 :=
  { b0 := ⟨xor (xor (xor (x.b0.val) x.b1.val) x.b2.val) x.b3.val⟩
    b1 := ⟨xor (xor (x.b1.val) x.b4.val) x.b5.val⟩
    b2 := ⟨xor (x.b3.val) x.b5.val⟩
    b3 := ⟨xor (x.b2.val) x.b3.val⟩
    b4 := ⟨x.b1.val⟩
    b5 := ⟨x.b5.val⟩ }

private def F64.p20 (x : F64) : F64 := F64.bmul (F64.p4Lin x) (F64.p16Lin x)
private def F64.p21 (x : F64) : F64 := F64.bmul x (F64.p20 x)
private def F64.p38 (x : F64) : F64 :=
  let x2 := F64.bmul x x
  let x4 := F64.bmul x2 x2
  let x8 := F64.bmul x4 x4
  let x16 := F64.bmul x8 x8
  let x32 := F64.bmul x16 x16
  F64.bmul (F64.bmul x2 x4) x32
private def F64.p64 (x : F64) : F64 :=
  let x2 := F64.bmul x x
  let x4 := F64.bmul x2 x2
  let x8 := F64.bmul x4 x4
  let x16 := F64.bmul x8 x8
  let x32 := F64.bmul x16 x16
  F64.bmul x32 x32

private lemma F64.p4_eq (x : F64) : F64.p4 x = x ^ 4 := by
  simp only [p4, bmul_eq]; ring
private lemma F64.p5_eq (x : F64) : F64.p5 x = x ^ 5 := by
  simp only [p5, p4, bmul_eq]; ring
private lemma F64.p4Lin_eq_p4 : ∀ x : F64, F64.p4Lin x = F64.p4 x :=
  F64.forall_bool _ (by decide)
private lemma F64.p16Lin_eq_comp : ∀ x : F64, F64.p16Lin x = F64.p4Lin (F64.p4Lin x) :=
  F64.forall_bool _ (by decide)
private lemma F64.p20_eq (x : F64) : F64.p20 x = x ^ 20 := by
  rw [F64.p20, F64.bmul_eq, F64.p16Lin_eq_comp, F64.p4Lin_eq_p4, F64.p4Lin_eq_p4, F64.p4_eq, F64.p4_eq]
  ring
private lemma F64.p21_eq (x : F64) : F64.p21 x = x ^ 21 := by
  rw [F64.p21, F64.bmul_eq, F64.p20_eq]
  ring
private lemma F64.p38_eq (x : F64) : F64.p38 x = x ^ 38 := by
  simp only [p38, bmul_eq]; ring
private lemma F64.p64_eq (x : F64) : F64.p64 x = x ^ 64 := by
  simp only [p64, bmul_eq]; ring

private def F64.tr (x : F64) : GF2 := x.b5

private lemma F64.tr_add (x y : F64) : F64.tr (x + y) = F64.tr x + F64.tr y := rfl

private lemma F64.tr_zero : F64.tr 0 = 0 := rfl

private lemma F64.tr_p4 : ∀ x : F64, F64.tr (F64.p4 x) = F64.tr x :=
  F64.forall_bool _ (by decide)

private lemma F64.tr_pow_four (x : F64) : F64.tr (x ^ 4) = F64.tr x := by
  rw [← F64.p4_eq]; exact F64.tr_p4 x

private lemma F64.p64_id : ∀ x : F64, F64.p64 x = x :=
  F64.forall_bool _ (by decide)

private lemma F64.pow_64 (x : F64) : x ^ 64 = x := by
  rw [← F64.p64_eq]; exact F64.p64_id x

private def F64.invVal : F64 → F64
  | ⟨⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ => ⟨⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩
  | ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ => ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩
  | ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ => ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩⟩
  | ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ => ⟨⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩⟩
  | ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ => ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩⟩
  | ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ => ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩⟩
  | ⟨⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ => ⟨⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩
  | ⟨⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ => ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩⟩
  | ⟨⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩ => ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩⟩
  | ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩ => ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩⟩
  | ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩ => ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩⟩
  | ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩ => ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩
  | ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩ => ⟨⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩⟩
  | ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩ => ⟨⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩⟩
  | ⟨⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩ => ⟨⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩
  | ⟨⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩ => ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩
  | ⟨⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩ => ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩⟩
  | ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩ => ⟨⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩⟩
  | ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩ => ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩⟩
  | ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩ => ⟨⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩⟩
  | ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩ => ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩
  | ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩ => ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩⟩
  | ⟨⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩ => ⟨⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩
  | ⟨⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩ => ⟨⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩
  | ⟨⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩ => ⟨⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩
  | ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩ => ⟨⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩
  | ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩ => ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩
  | ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩ => ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩⟩
  | ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩ => ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩
  | ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩ => ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩⟩
  | ⟨⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩ => ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩⟩
  | ⟨⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩ => ⟨⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩
  | ⟨⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩⟩ => ⟨⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩⟩
  | ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩⟩ => ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩
  | ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩⟩ => ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩
  | ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩⟩ => ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩
  | ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩⟩ => ⟨⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩⟩
  | ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩⟩ => ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩
  | ⟨⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩⟩ => ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩⟩
  | ⟨⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩⟩ => ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩
  | ⟨⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩⟩ => ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩
  | ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩⟩ => ⟨⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩⟩
  | ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩⟩ => ⟨⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩⟩
  | ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩⟩ => ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩
  | ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩⟩ => ⟨⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩
  | ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩⟩ => ⟨⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩
  | ⟨⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩⟩ => ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩
  | ⟨⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩⟩ => ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩⟩
  | ⟨⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩⟩ => ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩⟩
  | ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩⟩ => ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩
  | ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩⟩ => ⟨⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩⟩
  | ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩⟩ => ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩
  | ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩⟩ => ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩
  | ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩⟩ => ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩
  | ⟨⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩⟩ => ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩
  | ⟨⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩⟩ => ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩⟩
  | ⟨⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩⟩ => ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩⟩
  | ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩⟩ => ⟨⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩
  | ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩⟩ => ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩⟩
  | ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩⟩ => ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩⟩
  | ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩⟩ => ⟨⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩⟩
  | ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩⟩ => ⟨⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩
  | ⟨⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩⟩ => ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩
  | ⟨⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩⟩ => ⟨⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩⟩

private lemma F64.mul_invVal : ∀ x : F64, x ≠ 0 → F64.bmul x (F64.invVal x) = 1 := by
  rintro ⟨⟨b0⟩, ⟨b1⟩, ⟨b2⟩, ⟨b3⟩, ⟨b4⟩, ⟨b5⟩⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    dsimp only [F64.invVal] <;> decide

private lemma F64.pow_63 (x : F64) (hx : x ≠ 0) : x ^ 63 = 1 := by
  have hinv : x * F64.invVal x = 1 := by
    rw [← F64.bmul_eq]; exact F64.mul_invVal x hx
  calc x ^ 63 = x ^ 63 * (x * F64.invVal x) := by rw [hinv, mul_one]
    _ = x ^ 64 * F64.invVal x := by ring
    _ = x * F64.invVal x := by rw [F64.pow_64]
    _ = 1 := hinv

private lemma F64.p38_p5 : ∀ x : F64, F64.p38 (F64.p5 x) = x :=
  F64.forall_bool _ (by decide)

private lemma F64.pow_five_38 (x : F64) : (x ^ 5) ^ 38 = x := by
  rw [← F64.p5_eq, ← F64.p38_eq]; exact F64.p38_p5 x

private lemma F64.p5_p38 : ∀ x : F64, F64.p5 (F64.p38 x) = x :=
  F64.forall_bool _ (by decide)

private lemma F64.pow_38_five (x : F64) : (x ^ 38) ^ 5 = x := by
  rw [← F64.p38_eq, ← F64.p5_eq]; exact F64.p5_p38 x

private lemma F64.mul_ne_zero {a b : F64} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have ha63 := F64.pow_63 a ha
  have h1 : a ^ 62 * (a * b) = 0 := by rw [h, mul_zero]
  have h2 : a ^ 62 * (a * b) = a ^ 63 * b := by ring
  rw [h2, ha63, one_mul] at h1
  exact hb h1

private def F64.e5 : F64 := ⟨0, 0, 0, 0, 0, 1⟩

private lemma F64.tr_nondeg (x : F64) (hx : x ≠ 0) : ∃ y : F64, F64.tr (x * y) ≠ 0 := by
  refine ⟨F64.e5 * x ^ 62, ?_⟩
  have h1 : x * (F64.e5 * x ^ 62) = F64.e5 * x ^ 63 := by ring
  rw [h1, F64.pow_63 x hx, mul_one]
  decide

private lemma F64.tr_cocycle_comm (c a b : F64) :
    F64.tr (c * (b * a ^ 16 + a * b ^ 4)) = F64.tr ((c ^ 4 + c) * b ^ 4 * a) := by
  have h1 : F64.tr (c * (b * a ^ 16)) = F64.tr (c ^ 4 * b ^ 4 * a) := by
    rw [← F64.tr_pow_four (c * (b * a ^ 16))]
    have hpow : (c * (b * a ^ 16)) ^ 4 = c ^ 4 * b ^ 4 * a ^ 64 := by ring
    rw [hpow, F64.pow_64]
  rw [mul_add, F64.tr_add, h1, ← F64.tr_add]
  congr 1
  ring

private def F64.t : F64 := ⟨0, 1, 0, 0, 0, 0⟩
private def F64.cP : F64 := ⟨0, 0, 0, 0, 1, 0⟩
private def F64.cQ : F64 := ⟨0, 0, 1, 1, 1, 0⟩
private def F64.uP : F64 := ⟨1, 1, 0, 0, 0, 0⟩
private def F64.uQ : F64 := ⟨0, 1, 1, 0, 0, 0⟩

private lemma F64.uP_eq : F64.uP = F64.cP ^ 4 + F64.cP := by rw [← F64.p4_eq]; decide
private lemma F64.uQ_eq : F64.uQ = F64.cQ ^ 4 + F64.cQ := by rw [← F64.p4_eq]; decide
private lemma F64.uP_ne_zero : F64.cP ^ 4 + F64.cP ≠ 0 := by rw [← F64.uP_eq]; decide
private lemma F64.uQ_ne_zero : F64.cQ ^ 4 + F64.cQ ≠ 0 := by rw [← F64.uQ_eq]; decide

private structure SuzG where
  a : F64
  b : F64
  deriving DecidableEq

private lemma SuzG.ext {x y : SuzG} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; congr

private instance : Fintype SuzG :=
  Fintype.ofEquiv (F64 × F64)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun g => (g.a, g.b)
      left_inv := fun _ => rfl
      right_inv := fun g => by cases g; rfl }

private lemma SuzG.card_eq : Fintype.card SuzG = 2 ^ 12 := by
  have h : Fintype.card SuzG = Fintype.card (F64 × F64) :=
    Fintype.card_congr
      { toFun := fun g => (g.a, g.b)
        invFun := fun p => ⟨p.1, p.2⟩
        left_inv := fun g => by cases g; rfl
        right_inv := fun _ => rfl }
  rw [h, Fintype.card_prod, F64.card_eq]
  norm_num

private instance : One SuzG := ⟨⟨0, 0⟩⟩
private instance : Mul SuzG := ⟨fun x y => ⟨x.a + y.a, x.b + y.b + x.a * y.a ^ 4⟩⟩
private instance : Inv SuzG := ⟨fun x => ⟨x.a, x.b + x.a ^ 5⟩⟩

@[simp] private lemma SuzG.one_a : (1 : SuzG).a = 0 := rfl
@[simp] private lemma SuzG.one_b : (1 : SuzG).b = 0 := rfl
@[simp] private lemma SuzG.mul_a (x y : SuzG) : (x * y).a = x.a + y.a := rfl
@[simp] private lemma SuzG.mul_b (x y : SuzG) : (x * y).b = x.b + y.b + x.a * y.a ^ 4 := rfl
@[simp] private lemma SuzG.inv_a (x : SuzG) : (x⁻¹).a = x.a := rfl
@[simp] private lemma SuzG.inv_b (x : SuzG) : (x⁻¹).b = x.b + x.a ^ 5 := rfl

private instance : Group SuzG where
  one := 1
  mul := (· * ·)
  inv := (·⁻¹)
  mul_assoc x y z := by
    apply SuzG.ext
    · simp [add_assoc]
    · simp only [SuzG.mul_a, SuzG.mul_b, F64.pow_four_add]; ring
  one_mul x := by apply SuzG.ext <;> simp
  mul_one x := by apply SuzG.ext <;> simp
  inv_mul_cancel x := by
    apply SuzG.ext
    · simp [F64.add_self]
    · simp only [SuzG.mul_b, SuzG.inv_a, SuzG.inv_b, SuzG.one_b]
      have h1 : x.b + x.a ^ 5 + x.b + x.a * x.a ^ 4 = (x.b + x.b) + (x.a ^ 5 + x.a ^ 5) := by ring
      rw [h1, F64.add_self, F64.add_self, add_zero]

private lemma SuzG.sq_eq (x : SuzG) : x * x = ⟨0, x.a ^ 5⟩ := by
  apply SuzG.ext
  · simp [F64.add_self]
  · simp only [SuzG.mul_b]
    have h1 : x.b + x.b + x.a * x.a ^ 4 = (x.b + x.b) + x.a ^ 5 := by ring
    rw [h1, F64.add_self, zero_add]

private lemma SuzG.mem_center_iff (x : SuzG) : x ∈ Subgroup.center SuzG ↔ x.a = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hx
    by_contra hne
    have ht : F64.t ≠ 0 := by decide
    let y : SuzG := ⟨F64.t * x.a, 0⟩
    have hcomm := congr_arg SuzG.b (hx y)
    simp only [SuzG.mul_b, y, zero_add, add_zero] at hcomm
    have h2 : F64.t * x.a * x.a ^ 4 + x.a * (F64.t * x.a) ^ 4 = 0 := by
      have h3 : (x.b + F64.t * x.a * x.a ^ 4) + (x.b + F64.t * x.a * x.a ^ 4) = 0 :=
        F64.add_self _
      conv_lhs at h3 => arg 2; rw [hcomm]
      have h5 : (x.b + F64.t * x.a * x.a ^ 4) + (x.b + x.a * (F64.t * x.a) ^ 4) =
          (x.b + x.b) + (F64.t * x.a * x.a ^ 4 + x.a * (F64.t * x.a) ^ 4) := by ring
      rw [h5, F64.add_self, zero_add] at h3
      exact h3
    have hfac : F64.t * x.a * x.a ^ 4 + x.a * (F64.t * x.a) ^ 4 =
        F64.t * (F64.t ^ 3 + 1) * x.a ^ 5 := by ring
    rw [hfac] at h2
    have hne1 : F64.t ^ 3 + 1 ≠ 0 := by
      have : F64.t ^ 3 + 1 = F64.t * F64.t * F64.t + 1 := by ring
      rw [this]; decide
    have hne2 : x.a ^ 5 ≠ 0 := by
      intro h0
      have := congr_arg (fun z => z ^ 38) h0
      rw [F64.pow_five_38] at this
      exact hne (by simpa using this)
    exact F64.mul_ne_zero (F64.mul_ne_zero ht hne1) hne2 h2
  · intro ha y
    apply SuzG.ext <;> simp [ha, add_comm]

private lemma SuzG.card_center : Nat.card (Subgroup.center SuzG) = 64 := by
  have e : ↥(Subgroup.center SuzG) ≃ F64 :=
    { toFun := fun g => g.1.b
      invFun := fun b => ⟨⟨0, b⟩, (SuzG.mem_center_iff ⟨0, b⟩).mpr rfl⟩
      left_inv := fun ⟨⟨a, b⟩, hg⟩ => by
        have ha : a = 0 := (SuzG.mem_center_iff ⟨a, b⟩).mp hg
        subst ha; rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, F64.card_eq]

private lemma SuzG.orderOf_eq_two_iff (x : SuzG) : orderOf x = 2 ↔ x.a = 0 ∧ x.b ≠ 0 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 2)]
  constructor
  · rintro ⟨h2, h1⟩
    have hsq : x * x = 1 := by simpa [sq] using h2
    have ha5 : x.a ^ 5 = 0 := by
      have := congr_arg SuzG.b hsq
      simpa [SuzG.sq_eq] using this
    have ha : x.a = 0 := by
      have := congr_arg (fun z => z ^ 38) ha5
      rw [F64.pow_five_38] at this
      simpa using this
    refine ⟨ha, ?_⟩
    intro hb
    apply h1 1 (by norm_num) (by norm_num)
    simp only [pow_one]
    exact SuzG.ext (by simp [ha]) (by simp [hb])
  · rintro ⟨ha, hb⟩
    refine ⟨?_, ?_⟩
    · rw [sq, SuzG.sq_eq, ha]
      apply SuzG.ext <;> simp
    · intro m hm0 hm2
      have hm1 : m = 1 := by omega
      subst hm1
      simp only [pow_one]
      intro hx1
      exact hb (congr_arg SuzG.b hx1)

private def SuzG.scaleAut (u : F64ˣ) : MulAut SuzG where
  toFun g := ⟨(u : F64) * g.a, (u : F64) ^ 5 * g.b⟩
  invFun g := ⟨((u⁻¹ : F64ˣ) : F64) * g.a, ((u⁻¹ : F64ˣ) : F64) ^ 5 * g.b⟩
  left_inv g := by
    apply SuzG.ext <;> dsimp
    · rw [← mul_assoc]; simp
    · rw [← mul_assoc, ← mul_pow]; simp
  right_inv g := by
    apply SuzG.ext <;> dsimp
    · rw [← mul_assoc]; simp
    · rw [← mul_assoc, ← mul_pow]; simp
  map_mul' x y := by
    apply SuzG.ext <;> simp <;> ring

private def SuzG.scaleHom : F64ˣ →* MulAut SuzG where
  toFun := SuzG.scaleAut
  map_one' := by ext g; exact SuzG.ext (by simp [SuzG.scaleAut]) (by simp [SuzG.scaleAut])
  map_mul' u v := by
    ext g
    exact SuzG.ext (by dsimp [SuzG.scaleAut]; ring) (by dsimp [SuzG.scaleAut]; ring)

private lemma SuzG.isSuzukiTypeA : SuzukiTypeA SuzG := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact IsPGroup.of_card (by rw [Nat.card_eq_fintype_card, SuzG.card_eq])
  · refine ⟨⟨1, 0⟩, ⟨F64.t, 0⟩, ?_⟩
    intro h
    have hb := congr_arg SuzG.b h
    simp only [SuzG.mul_b, zero_add, add_zero, one_mul, mul_one, one_pow] at hb
    rw [← F64.p4_eq] at hb
    revert hb
    decide
  · refine ⟨⟨0, 1⟩, ⟨0, F64.t⟩, ?_, ?_, ?_⟩
    · intro h; have hb := congr_arg SuzG.b h; revert hb; decide
    · exact (SuzG.orderOf_eq_two_iff ⟨0, 1⟩).mpr ⟨rfl, by decide⟩
    · exact (SuzG.orderOf_eq_two_iff ⟨0, F64.t⟩).mpr ⟨rfl, by decide⟩
  · refine ⟨SuzG.scaleHom.range, ?_, ?_⟩
    · exact Group.isSolvable_of_surjective SuzG.scaleHom.rangeRestrict_surjective
    · intro x y hx hy
      obtain ⟨hxa, hxb⟩ := (SuzG.orderOf_eq_two_iff x).mp hx
      obtain ⟨hya, hyb⟩ := (SuzG.orderOf_eq_two_iff y).mp hy
      let r : F64 := (y.b * x.b ^ 62) ^ 38
      have hr_ne : r ≠ 0 := by
        intro h0
        have h1 := congr_arg (fun z => z ^ 5) h0
        rw [F64.pow_38_five] at h1
        have hxb62 : x.b ^ 62 ≠ 0 := by
          intro hx0
          have := F64.pow_63 x.b hxb
          have hpow : x.b ^ 63 = x.b * x.b ^ 62 := by ring
          rw [hpow, hx0, mul_zero] at this
          exact (by decide : (0 : F64) ≠ 1) this
        exact F64.mul_ne_zero hyb hxb62 (by simpa using h1)
      let u : F64ˣ :=
        { val := r
          inv := r ^ 62
          val_inv := by
            have h := F64.pow_63 r hr_ne
            have hp : r * r ^ 62 = r ^ 63 := by ring
            rw [hp, h]
          inv_val := by
            have h := F64.pow_63 r hr_ne
            have hp : r ^ 62 * r = r ^ 63 := by ring
            rw [hp, h] }
      refine ⟨⟨SuzG.scaleHom u, ⟨u, rfl⟩⟩, ?_⟩
      apply SuzG.ext
      · dsimp [SuzG.scaleHom, SuzG.scaleAut]; rw [hxa, hya, mul_zero]
      · dsimp [SuzG.scaleHom, SuzG.scaleAut, u, r]
        rw [F64.pow_38_five, mul_assoc]
        have hpow : x.b ^ 62 * x.b = x.b ^ 63 := by ring
        rw [hpow, F64.pow_63 x.b hxb, mul_one]
  · rw [Nat.card_eq_fintype_card, SuzG.card_eq, SuzG.card_center]
    norm_num

private structure Ext (c : F64) where
  a : F64
  b : F64
  z : GF2
  deriving DecidableEq

private lemma Ext.ext {c : F64} {x y : Ext c}
    (ha : x.a = y.a) (hb : x.b = y.b) (hz : x.z = y.z) : x = y := by
  cases x; cases y; congr

private instance (c : F64) : Fintype (Ext c) :=
  Fintype.ofEquiv (F64 × F64 × GF2)
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun g => (g.a, g.b, g.z)
      left_inv := fun _ => rfl
      right_inv := fun g => by cases g; rfl }

private lemma Ext.card_eq (c : F64) : Fintype.card (Ext c) = 2 ^ 13 := by
  have h : Fintype.card (Ext c) = Fintype.card (F64 × F64 × GF2) :=
    Fintype.card_congr
      { toFun := fun g => (g.a, g.b, g.z)
        invFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
        left_inv := fun g => by cases g; rfl
        right_inv := fun _ => rfl }
  rw [h, Fintype.card_prod, Fintype.card_prod, F64.card_eq, GF2.card_eq]
  norm_num

private instance (c : F64) : One (Ext c) := ⟨⟨0, 0, 0⟩⟩
private instance (c : F64) : Mul (Ext c) :=
  ⟨fun x y =>
    ⟨x.a + y.a, x.b + y.b + x.a * y.a ^ 4,
      x.z + y.z + F64.tr (c * (x.b * y.a ^ 16 + x.a * y.b ^ 4))⟩⟩
private instance (c : F64) : Inv (Ext c) :=
  ⟨fun x =>
    ⟨x.a, x.b + x.a ^ 5,
      x.z + F64.tr (c * ((x.b + x.a ^ 5) * x.a ^ 16 + x.a * x.b ^ 4))⟩⟩

@[simp] private lemma Ext.one_a {c : F64} : (1 : Ext c).a = 0 := rfl
@[simp] private lemma Ext.one_b {c : F64} : (1 : Ext c).b = 0 := rfl
@[simp] private lemma Ext.one_z {c : F64} : (1 : Ext c).z = 0 := rfl
@[simp] private lemma Ext.mul_a {c : F64} (x y : Ext c) : (x * y).a = x.a + y.a := rfl
@[simp] private lemma Ext.mul_b {c : F64} (x y : Ext c) :
    (x * y).b = x.b + y.b + x.a * y.a ^ 4 := rfl
@[simp] private lemma Ext.mul_z {c : F64} (x y : Ext c) :
    (x * y).z = x.z + y.z + F64.tr (c * (x.b * y.a ^ 16 + x.a * y.b ^ 4)) := rfl
@[simp] private lemma Ext.inv_a {c : F64} (x : Ext c) : (x⁻¹).a = x.a := rfl
@[simp] private lemma Ext.inv_b {c : F64} (x : Ext c) : (x⁻¹).b = x.b + x.a ^ 5 := rfl
@[simp] private lemma Ext.inv_z {c : F64} (x : Ext c) :
    (x⁻¹).z = x.z + F64.tr (c * ((x.b + x.a ^ 5) * x.a ^ 16 + x.a * x.b ^ 4)) := rfl

private instance (c : F64) : Group (Ext c) where
  one := 1
  mul := (· * ·)
  inv := (·⁻¹)
  mul_assoc x y z := by
    apply Ext.ext
    · simp [add_assoc]
    · simp only [Ext.mul_a, Ext.mul_b, F64.pow_four_add]; ring
    · simp only [Ext.mul_a, Ext.mul_b, Ext.mul_z]
      have hl : x.z + y.z + F64.tr (c * (x.b * y.a ^ 16 + x.a * y.b ^ 4)) + z.z +
          F64.tr (c * ((x.b + y.b + x.a * y.a ^ 4) * z.a ^ 16 + (x.a + y.a) * z.b ^ 4)) =
          (x.z + y.z + z.z) + (F64.tr (c * (x.b * y.a ^ 16 + x.a * y.b ^ 4)) +
            F64.tr (c * ((x.b + y.b + x.a * y.a ^ 4) * z.a ^ 16 + (x.a + y.a) * z.b ^ 4))) := by
        ring
      have hr : x.z + (y.z + z.z + F64.tr (c * (y.b * z.a ^ 16 + y.a * z.b ^ 4))) +
          F64.tr (c * (x.b * (y.a + z.a) ^ 16 + x.a * (y.b + z.b + y.a * z.a ^ 4) ^ 4)) =
          (x.z + y.z + z.z) + (F64.tr (c * (y.b * z.a ^ 16 + y.a * z.b ^ 4)) +
            F64.tr (c * (x.b * (y.a + z.a) ^ 16 + x.a * (y.b + z.b + y.a * z.a ^ 4) ^ 4))) := by
        ring
      rw [hl, hr]
      congr 1
      rw [← F64.tr_add, ← F64.tr_add]
      congr 1
      rw [F64.pow_sixteen_add, F64.pow_four_add, F64.pow_four_add]
      ring
  one_mul x := by apply Ext.ext <;> simp [F64.tr_zero]
  mul_one x := by apply Ext.ext <;> simp [F64.tr_zero]
  inv_mul_cancel x := by
    apply Ext.ext
    · simp [F64.add_self]
    · simp only [Ext.mul_b, Ext.inv_a, Ext.inv_b, Ext.one_b]
      have h1 : x.b + x.a ^ 5 + x.b + x.a * x.a ^ 4 = (x.b + x.b) + (x.a ^ 5 + x.a ^ 5) := by ring
      rw [h1, F64.add_self, F64.add_self, add_zero]
    · simp only [Ext.mul_z, Ext.inv_a, Ext.inv_b, Ext.inv_z, Ext.one_z]
      have h1 : x.z + F64.tr (c * ((x.b + x.a ^ 5) * x.a ^ 16 + x.a * x.b ^ 4)) + x.z +
          F64.tr (c * ((x.b + x.a ^ 5) * x.a ^ 16 + x.a * x.b ^ 4)) =
          (x.z + x.z) + (F64.tr (c * ((x.b + x.a ^ 5) * x.a ^ 16 + x.a * x.b ^ 4)) +
            F64.tr (c * ((x.b + x.a ^ 5) * x.a ^ 16 + x.a * x.b ^ 4))) := by ring
      rw [h1, GF2.add_self, GF2.add_self, add_zero]

private lemma Ext.sq_eq {c : F64} (x : Ext c) :
    x * x = ⟨0, x.a ^ 5, F64.tr ((c ^ 4 + c) * x.b ^ 4 * x.a)⟩ := by
  apply Ext.ext
  · simp [F64.add_self]
  · simp only [Ext.mul_b]
    have h1 : x.b + x.b + x.a * x.a ^ 4 = (x.b + x.b) + x.a ^ 5 := by ring
    rw [h1, F64.add_self, zero_add]
  · simp only [Ext.mul_z]
    rw [GF2.add_self, zero_add, F64.tr_cocycle_comm]

private def Ext.proj (c : F64) : Ext c →* SuzG where
  toFun x := ⟨x.a, x.b⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma Ext.proj_surj (c : F64) : Function.Surjective (Ext.proj c) :=
  fun g => ⟨⟨g.a, g.b, 0⟩, rfl⟩

private lemma Ext.mem_center_iff {c : F64} (hc : c ^ 4 + c ≠ 0) (x : Ext c) :
    x ∈ Subgroup.center (Ext c) ↔ x.a = 0 ∧ x.b = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hx
    have hproj : Ext.proj c x ∈ Subgroup.center SuzG := by
      rw [Subgroup.mem_center_iff]
      intro g
      obtain ⟨y, rfl⟩ := Ext.proj_surj c g
      rw [← map_mul, ← map_mul, hx y]
    have ha : x.a = 0 := (SuzG.mem_center_iff (Ext.proj c x)).mp hproj
    refine ⟨ha, ?_⟩
    by_contra hb
    have hb4 : x.b ^ 4 ≠ 0 := by
      intro h0
      have h1 := congr_arg (fun z => z ^ 16) h0
      have hp : (x.b ^ 4) ^ 16 = x.b ^ 64 := by ring
      rw [hp, F64.pow_64] at h1
      exact hb (by simpa using h1)
    obtain ⟨y, hy⟩ := F64.tr_nondeg ((c ^ 4 + c) * x.b ^ 4) (F64.mul_ne_zero hc hb4)
    have hcomm := congr_arg Ext.z (hx ⟨y, 0, 0⟩)
    simp only [Ext.mul_z, ha, zero_pow (by norm_num : 16 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
      mul_zero, zero_add, add_zero] at hcomm
    have hzero : F64.tr (c * (y * x.b ^ 4)) + F64.tr (c * (x.b * y ^ 16)) = 0 := by
      have h1 : (x.z + F64.tr (c * (y * x.b ^ 4))) + (x.z + F64.tr (c * (y * x.b ^ 4))) = 0 :=
        GF2.add_self _
      conv_lhs at h1 => arg 2; rw [hcomm]
      have h2 : (x.z + F64.tr (c * (y * x.b ^ 4))) + (x.z + F64.tr (c * (x.b * y ^ 16))) =
          (x.z + x.z) + (F64.tr (c * (y * x.b ^ 4)) + F64.tr (c * (x.b * y ^ 16))) := by ring
      rw [h2, GF2.add_self, zero_add] at h1
      exact h1
    rw [add_comm, ← F64.tr_add, ← mul_add, F64.tr_cocycle_comm] at hzero
    exact hy hzero
  · rintro ⟨ha, hb⟩ y
    apply Ext.ext <;> simp [ha, hb, add_comm, F64.tr_zero]

private lemma Ext.card_center {c : F64} (hc : c ^ 4 + c ≠ 0) :
    Nat.card (Subgroup.center (Ext c)) = 2 := by
  have e : ↥(Subgroup.center (Ext c)) ≃ GF2 :=
    { toFun := fun g => g.1.z
      invFun := fun z => ⟨⟨0, 0, z⟩, (Ext.mem_center_iff hc ⟨0, 0, z⟩).mpr ⟨rfl, rfl⟩⟩
      left_inv := fun ⟨⟨a, b, z⟩, hg⟩ => by
        obtain ⟨ha, hb⟩ := (Ext.mem_center_iff hc ⟨a, b, z⟩).mp hg
        subst ha; subst hb; rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, GF2.card_eq]

private lemma Ext.quot_equiv {c : F64} (hc : c ^ 4 + c ≠ 0) :
    Nonempty ((Ext c ⧸ Subgroup.center (Ext c)) ≃* SuzG) := by
  have hker : (Ext.proj c).ker = Subgroup.center (Ext c) := by
    ext x
    rw [MonoidHom.mem_ker, Ext.mem_center_iff hc]
    constructor
    · intro h
      exact ⟨congr_arg SuzG.a h, congr_arg SuzG.b h⟩
    · rintro ⟨ha, hb⟩
      exact SuzG.ext ha hb
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (Ext.proj c) (Ext.proj_surj c))⟩

private def IsNonTrivSq {H : Type} [Group H] (s : H) : Prop :=
  s ≠ 1 ∧ ∃ x : H, x * x = s

private def SqAdj {H : Type} [Group H] (s1 s2 : H) : Prop :=
  (∃ x1 : H, x1 * x1 = s1 ∧ x1 * s2 = s2 * x1) ∧
  (∃ x2 : H, x2 * x2 = s2 ∧ x2 * s1 = s1 * x2)

private def HasCommonNeighbor (H : Type) [Group H] : Prop :=
  ∀ s1 s2 : H, IsNonTrivSq s1 → IsNonTrivSq s2 →
    s1 * s2⁻¹ ∉ Subgroup.center H →
    ∃ s3 : H, IsNonTrivSq s3 ∧
      s3 * s1⁻¹ ∉ Subgroup.center H ∧ s3 * s2⁻¹ ∉ Subgroup.center H ∧
      SqAdj s1 s3 ∧ SqAdj s2 s3

private lemma hasCommonNeighbor_of_mulEquiv {H1 H2 : Type} [Group H1] [Group H2]
    (e : H1 ≃* H2) (h1 : HasCommonNeighbor H1) : HasCommonNeighbor H2 := by
  have hcent : ∀ x : H1, e x ∈ Subgroup.center H2 ↔ x ∈ Subgroup.center H1 := by
    intro x
    rw [Subgroup.mem_center_iff, Subgroup.mem_center_iff]
    constructor
    · intro h y
      apply e.injective
      rw [map_mul, map_mul]
      exact h (e y)
    · intro h y
      obtain ⟨y', rfl⟩ := e.surjective y
      rw [← map_mul, ← map_mul, h y']
  have hsq : ∀ s : H1, IsNonTrivSq (e s) ↔ IsNonTrivSq s := by
    intro s
    constructor
    · rintro ⟨hne, x, hx⟩
      refine ⟨fun h0 => hne (by rw [h0, map_one]), e.symm x, ?_⟩
      apply e.injective
      simpa [map_mul] using hx
    · rintro ⟨hne, x, hx⟩
      refine ⟨fun h0 => hne (e.injective (by simpa using h0)), e x, by rw [← map_mul, hx]⟩
  have hadj : ∀ s t : H1, SqAdj (e s) (e t) ↔ SqAdj s t := by
    intro s t
    constructor
    · rintro ⟨⟨x1, hx1, hc1⟩, ⟨x2, hx2, hc2⟩⟩
      refine ⟨⟨e.symm x1, e.injective (by simpa [map_mul] using hx1),
               e.injective (by simpa [map_mul] using hc1)⟩,
              ⟨e.symm x2, e.injective (by simpa [map_mul] using hx2),
               e.injective (by simpa [map_mul] using hc2)⟩⟩
    · rintro ⟨⟨x1, hx1, hc1⟩, ⟨x2, hx2, hc2⟩⟩
      refine ⟨⟨e x1, by rw [← map_mul, hx1], by rw [← map_mul, ← map_mul, hc1]⟩,
              ⟨e x2, by rw [← map_mul, hx2], by rw [← map_mul, ← map_mul, hc2]⟩⟩
  intro s1 s2 hs1 hs2 hnc
  obtain ⟨t1, rfl⟩ := e.surjective s1
  obtain ⟨t2, rfl⟩ := e.surjective s2
  have hnc' : t1 * t2⁻¹ ∉ Subgroup.center H1 := by
    intro hm; apply hnc; rw [← map_inv, ← map_mul]; exact (hcent _).mpr hm
  obtain ⟨t3, ht3, hn1, hn2, ha1, ha2⟩ := h1 t1 t2 ((hsq t1).mp hs1) ((hsq t2).mp hs2) hnc'
  refine ⟨e t3, (hsq t3).mpr ht3, ?_, ?_, (hadj t1 t3).mpr ha1, (hadj t2 t3).mpr ha2⟩
  · intro hm; apply hn1; rw [← map_inv, ← map_mul] at hm; exact (hcent _).mp hm
  · intro hm; apply hn2; rw [← map_inv, ← map_mul] at hm; exact (hcent _).mp hm

private def f64Adj (u a1 a2 : F64) : Prop :=
  F64.tr (F64.bmul (F64.bmul u (F64.p20 a2)) a1) = 0 ∧
  F64.tr (F64.bmul (F64.bmul u (F64.p20 a1)) a2) = 0

private instance (u a1 a2 : F64) : Decidable (f64Adj u a1 a2) :=
  inferInstanceAs (Decidable (_ ∧ _))

private lemma Ext.comm_with_sq_iff {c : F64} (x : Ext c) (b : F64) (z : GF2) :
    x * (⟨0, b, z⟩ : Ext c) = ⟨0, b, z⟩ * x ↔ F64.tr ((c ^ 4 + c) * b ^ 4 * x.a) = 0 := by
  constructor
  · intro h
    have hz := congr_arg Ext.z h
    simp only [Ext.mul_z, zero_pow (by norm_num : 16 ≠ 0), mul_zero, zero_mul, zero_add,
      add_zero] at hz
    have h0 : F64.tr (c * (x.a * b ^ 4)) + F64.tr (c * (b * x.a ^ 16)) = 0 := by
      have h1 : (x.z + z + F64.tr (c * (x.a * b ^ 4))) + (x.z + z + F64.tr (c * (x.a * b ^ 4))) = 0 :=
        GF2.add_self _
      conv_lhs at h1 => arg 2; rw [hz]
      have h2 : (x.z + z + F64.tr (c * (x.a * b ^ 4))) + (z + x.z + F64.tr (c * (b * x.a ^ 16))) =
          (x.z + x.z) + (z + z) + (F64.tr (c * (x.a * b ^ 4)) + F64.tr (c * (b * x.a ^ 16))) := by
        ring
      rw [h2, GF2.add_self, GF2.add_self, zero_add, zero_add] at h1
      exact h1
    rw [add_comm, ← F64.tr_add, ← mul_add, F64.tr_cocycle_comm] at h0
    exact h0
  · intro h
    apply Ext.ext
    · simp [add_comm]
    · simp [add_comm]
    · simp only [Ext.mul_z, zero_pow (by norm_num : 16 ≠ 0), mul_zero, zero_mul, zero_add, add_zero]
      have h0 : F64.tr (c * (x.a * b ^ 4)) + F64.tr (c * (b * x.a ^ 16)) = 0 := by
        rw [add_comm, ← F64.tr_add, ← mul_add, F64.tr_cocycle_comm]
        exact h
      have h1 : F64.tr (c * (x.a * b ^ 4)) = F64.tr (c * (b * x.a ^ 16)) := by
        have h2 : F64.tr (c * (x.a * b ^ 4)) + F64.tr (c * (b * x.a ^ 16)) +
            F64.tr (c * (b * x.a ^ 16)) = F64.tr (c * (b * x.a ^ 16)) := by
          rw [h0, zero_add]
        rw [add_assoc, GF2.add_self, add_zero] at h2
        exact h2
      rw [h1, add_comm x.z z]

private lemma Ext.sqAdj_iff {c : F64} (a1 a2 : F64) (z1 z2 : GF2)
    (hs1 : IsNonTrivSq (⟨0, a1 ^ 5, z1⟩ : Ext c)) (hs2 : IsNonTrivSq (⟨0, a2 ^ 5, z2⟩ : Ext c)) :
    SqAdj (⟨0, a1 ^ 5, z1⟩ : Ext c) ⟨0, a2 ^ 5, z2⟩ ↔ f64Adj (c ^ 4 + c) a1 a2 := by
  have root_a : ∀ (a : F64) (z : GF2) (x : Ext c), x * x = ⟨0, a ^ 5, z⟩ → x.a = a := by
    intro a z x hx
    have hb : x.a ^ 5 = a ^ 5 := by
      have := congr_arg Ext.b hx
      simpa [Ext.sq_eq] using this
    have := congr_arg (fun w => w ^ 38) hb
    rw [F64.pow_five_38, F64.pow_five_38] at this
    exact this
  have hpow20 : ∀ a : F64, (a ^ 5) ^ 4 = F64.p20 a := fun a => by rw [F64.p20_eq]; ring
  simp only [f64Adj, F64.bmul_eq]
  constructor
  · rintro ⟨⟨x1, hx1, hc1⟩, ⟨x2, hx2, hc2⟩⟩
    have ha1 := root_a a1 z1 x1 hx1
    have ha2 := root_a a2 z2 x2 hx2
    have h1 := (Ext.comm_with_sq_iff x1 (a2 ^ 5) z2).mp hc1
    have h2 := (Ext.comm_with_sq_iff x2 (a1 ^ 5) z1).mp hc2
    rw [ha1, hpow20] at h1
    rw [ha2, hpow20] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨_, x1, hx1⟩ := hs1
    obtain ⟨_, x2, hx2⟩ := hs2
    refine ⟨⟨x1, hx1, ?_⟩, ⟨x2, hx2, ?_⟩⟩
    · rw [Ext.comm_with_sq_iff, root_a a1 z1 x1 hx1, hpow20]
      exact h1
    · rw [Ext.comm_with_sq_iff, root_a a2 z2 x2 hx2, hpow20]
      exact h2

private def f64Rep : Fin 3 → F64
  | 0 => ⟨1, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0, 0⟩

private def f64InvRep : Fin 3 → F64
  | 0 => ⟨1, 0, 0, 0, 0, 0⟩
  | 1 => ⟨1, 0, 0, 0, 0, 1⟩
  | 2 => ⟨1, 0, 0, 0, 1, 1⟩

private lemma f64_rep_mul_inv : ∀ r : Fin 3, f64Rep r * f64InvRep r = 1 := by
  intro r; fin_cases r <;> decide

private lemma f64_coset_check :
    ∀ a : F64, a ≠ 0 → ∃ r : Fin 3, F64.p21 (F64.bmul a (f64InvRep r)) = 1 :=
  F64.forall_bool _ (by decide)

private lemma f64_coset_decomp (a : F64) (ha : a ≠ 0) :
    ∃ r : Fin 3, ∃ w : F64, w ≠ 0 ∧ w ^ 21 = 1 ∧ a = f64Rep r * w := by
  obtain ⟨r, hr⟩ := f64_coset_check a ha
  rw [F64.bmul_eq] at hr
  refine ⟨r, a * f64InvRep r, ?_, by rw [← F64.p21_eq]; exact hr, ?_⟩
  · intro h0
    rw [h0] at hr
    revert hr; decide
  · rw [← mul_assoc, mul_comm (f64Rep r) a, mul_assoc, f64_rep_mul_inv, mul_one]

private def cnWit0 (b0 b1 b2 b3 b4 b5 : Bool) : F64 :=
  (cond b0 (cond b1 (cond b2 (cond b3 (cond b4 (cond b5 ⟨⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩ ⟨⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩) (cond b5 ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩)) (cond b4 (cond b5 ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩) (cond b5 ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩))) (cond b3 (cond b4 (cond b5 ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩⟩ ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩) (cond b5 ⟨⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩⟩ ⟨⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩)) (cond b4 (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩⟩) (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩ ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩)))) (cond b2 (cond b3 (cond b4 (cond b5 ⟨⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩⟩ ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩) (cond b5 ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩)) (cond b4 (cond b5 ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩) (cond b5 ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩))) (cond b3 (cond b4 (cond b5 ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩⟩ ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩) (cond b5 ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩)) (cond b4 (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩) (cond b5 ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩))))) (cond b1 (cond b2 (cond b3 (cond b4 (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩) (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩)) (cond b4 (cond b5 ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩) (cond b5 ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩))) (cond b3 (cond b4 (cond b5 ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩⟩ ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩) (cond b5 ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩)) (cond b4 (cond b5 ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩⟩ ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩) (cond b5 ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩)))) (cond b2 (cond b3 (cond b4 (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩) (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩ ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩)) (cond b4 (cond b5 ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩) (cond b5 ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩))) (cond b3 (cond b4 (cond b5 ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩⟩ ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩) (cond b5 ⟨⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩ ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩)) (cond b4 (cond b5 ⟨⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩⟩ ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩) (cond b5 ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩))))))

private def cnWit1 (b0 b1 b2 b3 b4 b5 : Bool) : F64 :=
  (cond b0 (cond b1 (cond b2 (cond b3 (cond b4 (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩) (cond b5 ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩ ⟨⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩⟩)) (cond b4 (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩⟩ ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩) (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩⟩))) (cond b3 (cond b4 (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩) (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩ ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩)) (cond b4 (cond b5 ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩⟩) (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩)))) (cond b2 (cond b3 (cond b4 (cond b5 ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩) (cond b5 ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩)) (cond b4 (cond b5 ⟨⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩⟩ ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩) (cond b5 ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩))) (cond b3 (cond b4 (cond b5 ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩) (cond b5 ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩⟩)) (cond b4 (cond b5 ⟨⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩) (cond b5 ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩))))) (cond b1 (cond b2 (cond b3 (cond b4 (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩) (cond b5 ⟨⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩)) (cond b4 (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩ ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩) (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩))) (cond b3 (cond b4 (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩⟩) (cond b5 ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩⟩)) (cond b4 (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩⟩) (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩)))) (cond b2 (cond b3 (cond b4 (cond b5 ⟨⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩) (cond b5 ⟨⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩)) (cond b4 (cond b5 ⟨⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩⟩ ⟨⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩) (cond b5 ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩⟩))) (cond b3 (cond b4 (cond b5 ⟨⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩ ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩⟩) (cond b5 ⟨⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩ ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩)) (cond b4 (cond b5 ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩ ⟨⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩⟩) (cond b5 ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩))))))

private def cnWit2 (b0 b1 b2 b3 b4 b5 : Bool) : F64 :=
  (cond b0 (cond b1 (cond b2 (cond b3 (cond b4 (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩) (cond b5 ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩)) (cond b4 (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩) (cond b5 ⟨⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩))) (cond b3 (cond b4 (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩) (cond b5 ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩)) (cond b4 (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩) (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩)))) (cond b2 (cond b3 (cond b4 (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩) (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩)) (cond b4 (cond b5 ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩) (cond b5 ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩))) (cond b3 (cond b4 (cond b5 ⟨⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩) (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩)) (cond b4 (cond b5 ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩) (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩))))) (cond b1 (cond b2 (cond b3 (cond b4 (cond b5 ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩) (cond b5 ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩)) (cond b4 (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩⟩) (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩ ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩))) (cond b3 (cond b4 (cond b5 ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩) (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩)) (cond b4 (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩) (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩⟩)))) (cond b2 (cond b3 (cond b4 (cond b5 ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩) (cond b5 ⟨⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩)) (cond b4 (cond b5 ⟨⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩) (cond b5 ⟨⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩))) (cond b3 (cond b4 (cond b5 ⟨⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩⟩) (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩⟩)) (cond b4 (cond b5 ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩) (cond b5 ⟨⟨true⟩, ⟨true⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩ ⟨⟨true⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩, ⟨false⟩, ⟨false⟩⟩))))))

private lemma uQ_cn_rep0 :
    ∀ b0 b1 b2 b3 b4 b5 : Bool,
      let a2 : F64 := ⟨⟨b0⟩, ⟨b1⟩, ⟨b2⟩, ⟨b3⟩, ⟨b4⟩, ⟨b5⟩⟩
      let a3 : F64 := cnWit0 b0 b1 b2 b3 b4 b5
      a2 ≠ 0 → a2 ≠ f64Rep 0 →
        a3 ≠ 0 ∧ a3 ≠ f64Rep 0 ∧ a3 ≠ a2 ∧
          f64Adj F64.uQ (f64Rep 0) a3 ∧ f64Adj F64.uQ a2 a3 := by
  intro b0 b1 b2 b3 b4 b5
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    dsimp only [cnWit0, f64Rep, cond] <;> decide

private lemma uQ_cn_rep1 :
    ∀ b0 b1 b2 b3 b4 b5 : Bool,
      let a2 : F64 := ⟨⟨b0⟩, ⟨b1⟩, ⟨b2⟩, ⟨b3⟩, ⟨b4⟩, ⟨b5⟩⟩
      let a3 : F64 := cnWit1 b0 b1 b2 b3 b4 b5
      a2 ≠ 0 → a2 ≠ f64Rep 1 →
        a3 ≠ 0 ∧ a3 ≠ f64Rep 1 ∧ a3 ≠ a2 ∧
          f64Adj F64.uQ (f64Rep 1) a3 ∧ f64Adj F64.uQ a2 a3 := by
  intro b0 b1 b2 b3 b4 b5
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    dsimp only [cnWit1, f64Rep, cond] <;> decide

private lemma uQ_cn_rep2 :
    ∀ b0 b1 b2 b3 b4 b5 : Bool,
      let a2 : F64 := ⟨⟨b0⟩, ⟨b1⟩, ⟨b2⟩, ⟨b3⟩, ⟨b4⟩, ⟨b5⟩⟩
      let a3 : F64 := cnWit2 b0 b1 b2 b3 b4 b5
      a2 ≠ 0 → a2 ≠ f64Rep 2 →
        a3 ≠ 0 ∧ a3 ≠ f64Rep 2 ∧ a3 ≠ a2 ∧
          f64Adj F64.uQ (f64Rep 2) a3 ∧ f64Adj F64.uQ a2 a3 := by
  intro b0 b1 b2 b3 b4 b5
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    dsimp only [cnWit2, f64Rep, cond] <;> decide

private lemma uQ_cn_reps (r : Fin 3) (a2 : F64) (h0 : a2 ≠ 0) (hr : a2 ≠ f64Rep r) :
    ∃ a3 : F64, a3 ≠ 0 ∧ a3 ≠ f64Rep r ∧ a3 ≠ a2 ∧
      f64Adj F64.uQ (f64Rep r) a3 ∧ f64Adj F64.uQ a2 a3 := by
  rcases a2 with ⟨⟨b0⟩, ⟨b1⟩, ⟨b2⟩, ⟨b3⟩, ⟨b4⟩, ⟨b5⟩⟩
  fin_cases r
  · exact ⟨cnWit0 b0 b1 b2 b3 b4 b5, uQ_cn_rep0 b0 b1 b2 b3 b4 b5 h0 hr⟩
  · exact ⟨cnWit1 b0 b1 b2 b3 b4 b5, uQ_cn_rep1 b0 b1 b2 b3 b4 b5 h0 hr⟩
  · exact ⟨cnWit2 b0 b1 b2 b3 b4 b5, uQ_cn_rep2 b0 b1 b2 b3 b4 b5 h0 hr⟩

private lemma uQ_hasCommonNeighbor : HasCommonNeighbor (Ext F64.cQ) := by
  intro s1 s2 hs1 hs2 hnc
  rcases hs1 with ⟨hs1_ne, x1, rfl⟩
  rcases hs2 with ⟨hs2_ne, x2, rfl⟩
  have hs1' : IsNonTrivSq (x1 * x1) := ⟨hs1_ne, x1, rfl⟩
  have hs2' : IsNonTrivSq (x2 * x2) := ⟨hs2_ne, x2, rfl⟩
  have ha1 : x1.a ≠ 0 := by
    intro h0
    apply hs1_ne
    rw [Ext.sq_eq, h0]
    apply Ext.ext <;> simp [F64.tr_zero]
  have ha2 : x2.a ≠ 0 := by
    intro h0
    apply hs2_ne
    rw [Ext.sq_eq, h0]
    apply Ext.ext <;> simp [F64.tr_zero]
  have ha12 : x1.a ≠ x2.a := by
    intro heq
    apply hnc
    rw [Ext.mem_center_iff F64.uQ_ne_zero]
    rw [Ext.sq_eq, Ext.sq_eq, heq]
    constructor
    · simp
    · simp [F64.add_self]
  obtain ⟨r, w, hw_ne, hw21, hxw⟩ := f64_coset_decomp x1.a ha1
  let w_inv : F64 := w ^ 62
  have hww : w * w_inv = 1 := by
    have hp : w * w ^ 62 = w ^ 63 := by ring
    exact hp.trans (F64.pow_63 w hw_ne)
  have hwinv_ne : w_inv ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hww; exact (by decide : (0 : F64) ≠ 1) hww
  let a2' : F64 := x2.a * w_inv
  have ha2'_ne : a2' ≠ 0 := F64.mul_ne_zero ha2 hwinv_ne
  have ha2'_ne_r : a2' ≠ f64Rep r := by
    intro heq
    apply ha12
    calc x1.a = f64Rep r * w := hxw
      _ = a2' * w := by rw [heq]
      _ = x2.a * (w * w_inv) := by dsimp [a2']; ring
      _ = x2.a := by rw [hww, mul_one]
  obtain ⟨a3', ha3'_ne, ha3'_r, ha3'_2, hadj1, hadj2⟩ := uQ_cn_reps r a2' ha2'_ne ha2'_ne_r
  let a3 : F64 := a3' * w
  have ha3_ne : a3 ≠ 0 := F64.mul_ne_zero ha3'_ne hw_ne
  have ha3_1 : a3 ≠ x1.a := by
    intro h; apply ha3'_r
    calc a3' = a3' * (w * w_inv) := by rw [hww, mul_one]
      _ = a3 * w_inv := by dsimp [a3]; ring
      _ = (f64Rep r * w) * w_inv := by rw [h, hxw]
      _ = f64Rep r * (w * w_inv) := by ring
      _ = f64Rep r := by rw [hww, mul_one]
  have ha3_2 : a3 ≠ x2.a := by
    intro h; apply ha3'_2
    calc a3' = a3' * (w * w_inv) := by rw [hww, mul_one]
      _ = a3 * w_inv := by dsimp [a3]; ring
      _ = a2' := by rw [h]
  have hscale : ∀ x y : F64, f64Adj F64.uQ (x * w) (y * w) ↔ f64Adj F64.uQ x y := by
    intro x y
    have hm : ∀ u v : F64, F64.p20 (u * w) * (v * w) = F64.p20 u * v := by
      intro u v
      rw [F64.p20_eq, F64.p20_eq]
      have h : (u * w) ^ 20 * (v * w) = (u ^ 20 * v) * w ^ 21 := by ring
      rw [h, hw21, mul_one]
    simp only [f64Adj, F64.bmul_eq, mul_assoc, hm]
  have hadj1' : f64Adj (F64.cQ ^ 4 + F64.cQ) x1.a a3 := by
    rw [← F64.uQ_eq, hxw]; exact (hscale (f64Rep r) a3').mpr hadj1
  have hadj2' : f64Adj (F64.cQ ^ 4 + F64.cQ) x2.a a3 := by
    have hx2_eq : x2.a = a2' * w := by
      dsimp [a2']; rw [mul_assoc, mul_comm w_inv w, hww, mul_one]
    rw [← F64.uQ_eq, hx2_eq]; exact (hscale a2' a3').mpr hadj2
  let x3 : Ext F64.cQ := ⟨a3, 0, 0⟩
  have hx3_sq : x3 * x3 = ⟨0, a3 ^ 5, 0⟩ := by
    rw [Ext.sq_eq]; apply Ext.ext <;> simp [x3, F64.tr_zero]
  have hs3 : IsNonTrivSq (x3 * x3) := by
    refine ⟨?_, x3, rfl⟩
    intro h0
    have hb := congr_arg Ext.b (hx3_sq.symm.trans h0)
    have h1 := congr_arg (fun z => z ^ 38) hb
    rw [F64.pow_five_38] at h1
    exact ha3_ne (by simpa using h1)
  have hnc_of_ne : ∀ y : Ext F64.cQ, a3 ≠ y.a → (x3 * x3) * (y * y)⁻¹ ∉ Subgroup.center (Ext F64.cQ) := by
    intro y hne hm
    obtain ⟨_, hb⟩ := (Ext.mem_center_iff F64.uQ_ne_zero _).mp hm
    rw [hx3_sq, Ext.sq_eq] at hb
    simp only [Ext.mul_b, Ext.inv_a, Ext.inv_b, zero_pow (by norm_num : 5 ≠ 0),
      zero_pow (by norm_num : 4 ≠ 0), mul_zero, add_zero] at hb
    have heq5 : a3 ^ 5 = y.a ^ 5 := by
      have h2 : a3 ^ 5 + y.a ^ 5 + y.a ^ 5 = y.a ^ 5 := by rw [hb, zero_add]
      rw [add_assoc, F64.add_self, add_zero] at h2
      exact h2
    have heq := congr_arg (fun z => z ^ 38) heq5
    rw [F64.pow_five_38, F64.pow_five_38] at heq
    exact hne heq
  refine ⟨x3 * x3, hs3, hnc_of_ne x1 ha3_1, hnc_of_ne x2 ha3_2, ?_, ?_⟩
  · rw [Ext.sq_eq, hx3_sq]
    exact (Ext.sqAdj_iff x1.a a3 _ 0 (by simpa [Ext.sq_eq] using hs1') (by simpa [hx3_sq] using hs3)).mpr hadj1'
  · rw [Ext.sq_eq, hx3_sq]
    exact (Ext.sqAdj_iff x2.a a3 _ 0 (by simpa [Ext.sq_eq] using hs2') (by simpa [hx3_sq] using hs3)).mpr hadj2'

private def a2Bad : F64 := ⟨0, 1, 0, 0, 0, 1⟩

private lemma uP_no_cn :
    ∀ a3 : F64, a3 ≠ 0 → a3 ≠ 1 → a3 ≠ a2Bad →
      ¬ (f64Adj F64.uP 1 a3 ∧ f64Adj F64.uP a2Bad a3) :=
  F64.forall_bool _ (by decide)

private lemma uP_not_hasCommonNeighbor : ¬ HasCommonNeighbor (Ext F64.cP) := by
  intro hcn
  let x1 : Ext F64.cP := ⟨1, 0, 0⟩
  let x2 : Ext F64.cP := ⟨a2Bad, 0, 0⟩
  have hx1_sq : x1 * x1 = ⟨0, 1 ^ 5, 0⟩ := by
    rw [Ext.sq_eq]; apply Ext.ext <;> simp [x1, F64.tr_zero]
  have hx2_sq : x2 * x2 = ⟨0, a2Bad ^ 5, 0⟩ := by
    rw [Ext.sq_eq]; apply Ext.ext <;> simp [x2, F64.tr_zero]
  have hs1 : IsNonTrivSq (x1 * x1) := ⟨by rw [hx1_sq, ← F64.p5_eq]; decide, x1, rfl⟩
  have hs2 : IsNonTrivSq (x2 * x2) := ⟨by rw [hx2_sq, ← F64.p5_eq]; decide, x2, rfl⟩
  have hnc12 : (x1 * x1) * (x2 * x2)⁻¹ ∉ Subgroup.center (Ext F64.cP) := by
    rw [Ext.mem_center_iff F64.uP_ne_zero]
    rw [hx1_sq, hx2_sq]
    rintro ⟨_, hb⟩
    simp only [Ext.mul_b, Ext.inv_a, Ext.inv_b, zero_pow (by norm_num : 5 ≠ 0),
      zero_pow (by norm_num : 4 ≠ 0), mul_zero, add_zero] at hb
    rw [← F64.p5_eq, ← F64.p5_eq] at hb
    revert hb
    decide
  obtain ⟨s3, hs3, hnc31, hnc32, hadj1, hadj2⟩ := hcn (x1 * x1) (x2 * x2) hs1 hs2 hnc12
  rcases hs3 with ⟨hs3_ne, x3, rfl⟩
  have hs3' : IsNonTrivSq (x3 * x3) := ⟨hs3_ne, x3, rfl⟩
  have ha3_ne : x3.a ≠ 0 := by
    intro h0; apply hs3_ne; rw [Ext.sq_eq, h0]; apply Ext.ext <;> simp [F64.tr_zero]
  have ha3_1 : x3.a ≠ 1 := by
    intro h1; apply hnc31
    rw [Ext.mem_center_iff F64.uP_ne_zero, Ext.sq_eq, hx1_sq, h1]
    exact ⟨by simp, by simp [F64.add_self]⟩
  have ha3_2 : x3.a ≠ a2Bad := by
    intro h2; apply hnc32
    rw [Ext.mem_center_iff F64.uP_ne_zero, Ext.sq_eq, hx2_sq, h2]
    exact ⟨by simp, by simp [F64.add_self]⟩
  rw [hx1_sq, Ext.sq_eq] at hadj1
  rw [hx2_sq, Ext.sq_eq] at hadj2
  have hf1 := (Ext.sqAdj_iff 1 x3.a 0 _ (by simpa [hx1_sq] using hs1)
    (by simpa [Ext.sq_eq] using hs3')).mp hadj1
  have hf2 := (Ext.sqAdj_iff a2Bad x3.a 0 _ (by simpa [hx2_sq] using hs2)
    (by simpa [Ext.sq_eq] using hs3')).mp hadj2
  rw [← F64.uP_eq] at hf1 hf2
  exact uP_no_cn x3.a ha3_ne ha3_1 ha3_2 ⟨hf1, hf2⟩

end OMA.S_mo_298623

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298623.main) := by
  intro h
  have hP : IsPGroup 2 (OMA.S_mo_298623.Ext OMA.S_mo_298623.F64.cP) :=
    IsPGroup.of_card (by rw [Nat.card_eq_fintype_card, OMA.S_mo_298623.Ext.card_eq])
  have hQ : IsPGroup 2 (OMA.S_mo_298623.Ext OMA.S_mo_298623.F64.cQ) :=
    IsPGroup.of_card (by rw [Nat.card_eq_fintype_card, OMA.S_mo_298623.Ext.card_eq])
  obtain ⟨e⟩ := h OMA.S_mo_298623.SuzG
    (OMA.S_mo_298623.Ext OMA.S_mo_298623.F64.cP)
    (OMA.S_mo_298623.Ext OMA.S_mo_298623.F64.cQ)
    OMA.S_mo_298623.SuzG.isSuzukiTypeA hP hQ
    (OMA.S_mo_298623.Ext.card_center OMA.S_mo_298623.F64.uP_ne_zero)
    (OMA.S_mo_298623.Ext.card_center OMA.S_mo_298623.F64.uQ_ne_zero)
    (OMA.S_mo_298623.Ext.quot_equiv OMA.S_mo_298623.F64.uP_ne_zero)
    (OMA.S_mo_298623.Ext.quot_equiv OMA.S_mo_298623.F64.uQ_ne_zero)
  exact OMA.S_mo_298623.uP_not_hasCommonNeighbor
    (OMA.S_mo_298623.hasCommonNeighbor_of_mulEquiv e.symm OMA.S_mo_298623.uQ_hasCommonNeighbor)
