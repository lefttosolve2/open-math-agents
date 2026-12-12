import OMAStatements.S_mo_275100
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OMA.P_mo_275100
open OMA.S_mo_275100

lemma mul_zero' (R : RingWithHalf) (x : R.Carrier) : R.mul x R.zero = R.zero := by
  have h : R.mul x R.zero = R.add (R.mul x R.zero) (R.mul x R.zero) := by
    rw [← R.left_distrib, R.zero_add]
  calc R.mul x R.zero = R.add R.zero (R.mul x R.zero) := (R.zero_add _).symm
    _ = R.add (R.add (R.neg (R.mul x R.zero)) (R.mul x R.zero)) (R.mul x R.zero) := by
        rw [R.add_left_neg]
    _ = R.add (R.neg (R.mul x R.zero)) (R.mul x R.zero) := by rw [R.add_assoc, ← h]
    _ = R.zero := R.add_left_neg _

instance iAdd (R : RingWithHalf) : Add R.Carrier := ⟨R.add⟩
instance iZero (R : RingWithHalf) : Zero R.Carrier := ⟨R.zero⟩
instance iNeg (R : RingWithHalf) : Neg R.Carrier := ⟨R.neg⟩
instance iMul (R : RingWithHalf) : Mul R.Carrier := ⟨R.mul⟩
instance iOne (R : RingWithHalf) : One R.Carrier := ⟨R.one⟩
instance iSub (R : RingWithHalf) : Sub R.Carrier := ⟨fun a b => R.add a (R.neg b)⟩

instance inst (R : RingWithHalf) : CommRing R.Carrier where
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := fun a => (R.add_comm a R.zero).trans (R.zero_add a)
  add_comm := R.add_comm
  neg_add_cancel := R.add_left_neg
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := fun a => (R.mul_comm a R.one).trans (R.one_mul a)
  left_distrib := R.left_distrib
  right_distrib := fun a b c => by
    show R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
    rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]
  zero_mul := fun a => (R.mul_comm R.zero a).trans (mul_zero' R a)
  mul_zero := mul_zero' R
  mul_comm := R.mul_comm
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

variable {R : RingWithHalf}
@[simp] lemma add_eq (a b : R.Carrier) : R.add a b = a + b := rfl
@[simp] lemma mul_eq (a b : R.Carrier) : R.mul a b = a * b := rfl
@[simp] lemma neg_eq (a : R.Carrier) : R.neg a = -a := rfl
@[simp] lemma zero_eq : R.zero = 0 := rfl
@[simp] lemma one_eq : R.one = 1 := rfl

lemma H (R : RingWithHalf) : (1 + 1 : R.Carrier) * R.half = 1 := R.two_mul_half


lemma partA (R : RingWithHalf) :
    (∀ ω : Form2 R, hodgeStar (hodgeStar ω) = ω) ∧
     (∀ α β : Form2 R, inner2 (hodgeStar α) β = inner2 α (hodgeStar β)) ∧
     (∀ ω : Form2 R, ∃ ωp ωm : Form2 R,
       ω = addForm2 ωp ωm ∧
       hodgeStar ωp = ωp ∧
       hodgeStar ωm = negForm2 ωm ∧
       inner2 ωp ωm = R.zero ∧
       ∀ ωp' ωm' : Form2 R,
         ω = addForm2 ωp' ωm' → hodgeStar ωp' = ωp' → hodgeStar ωm' = negForm2 ωm' →
         ωp' = ωp ∧ ωm' = ωm) := by
  have H := H R
  set h := R.half
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a12, a13, a14, a23, a24, a34⟩
    simp [hodgeStar]
  · rintro ⟨a12, a13, a14, a23, a24, a34⟩ ⟨b12, b13, b14, b23, b24, b34⟩
    simp only [hodgeStar, inner2, add_eq, mul_eq, neg_eq]
    ring
  · rintro ⟨a12, a13, a14, a23, a24, a34⟩
    refine ⟨⟨h*(a12+a34), h*(a13-a24), h*(a14+a23), h*(a23+a14), h*(a24-a13), h*(a34+a12)⟩,
      ⟨h*(a12-a34), h*(a13+a24), h*(a14-a23), h*(a23-a14), h*(a24+a13), h*(a34-a12)⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · simp only [addForm2, Form2.mk.injEq, add_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · linear_combination (-a12) * H
      · linear_combination (-a13) * H
      · linear_combination (-a14) * H
      · linear_combination (-a23) * H
      · linear_combination (-a24) * H
      · linear_combination (-a34) * H
    · simp only [hodgeStar, Form2.mk.injEq, neg_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · simp only [hodgeStar, negForm2, Form2.mk.injEq, neg_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · simp only [inner2, add_eq, mul_eq, zero_eq]
      ring
    · rintro ⟨p12, p13, p14, p23, p24, p34⟩ ⟨m12, m13, m14, m23, m24, m34⟩ hω hp hm
      simp only [addForm2, hodgeStar, negForm2, Form2.mk.injEq, add_eq, neg_eq] at hω hp hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hω
      obtain ⟨p1, p2, p3, -, -, -⟩ := hp
      obtain ⟨m1, m2, m3, -, -, -⟩ := hm
      rw [neg_inj] at m2
      subst p1 p2 p3 m1 m2 m3
      simp only [Form2.mk.injEq]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      first
        | ring1
        | linear_combination (-p23) * H | linear_combination (p23) * H
        | linear_combination (-p24) * H | linear_combination (p24) * H
        | linear_combination (-p34) * H | linear_combination (p34) * H
        | linear_combination (-m12) * H | linear_combination (m12) * H
        | linear_combination (-m14) * H | linear_combination (m14) * H
        | linear_combination (-m24) * H


lemma partB (R : RingWithHalf) :
    (∀ u : Vec4 R, acsI (acsI u) = neg4 u) ∧
     (∀ u v : Vec4 R, inner4 (acsI u) (acsI v) = inner4 u v) ∧
     (∀ u v : Vec4 R, inner4 (acsI u) v = evalForm2 (omegaPrime R) u v) ∧
     IsType20 (gen20 R) ∧
     IsType02 (gen02 R) ∧
     IsType11 (ofReal2 (omegaPrime R)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x1, x2, x3, x4⟩
    simp [acsI, neg4]
  · rintro ⟨x1, x2, x3, x4⟩ ⟨y1, y2, y3, y4⟩
    simp only [acsI, inner4, add_eq, mul_eq, neg_eq]
    ring
  · rintro ⟨x1, x2, x3, x4⟩ ⟨y1, y2, y3, y4⟩
    simp only [acsI, inner4, evalForm2, omegaPrime, add_eq, mul_eq, neg_eq, zero_eq, one_eq]
    ring
  · rintro ⟨x1, x2, x3, x4⟩ ⟨y1, y2, y3, y4⟩
    simp only [gen20, addForm2C, smulForm2C, ofReal2, sdW2, sdW3, acsI, evalForm2C, cAdd, cMul, cI, cOfReal, ComplexR.mk.injEq, add_eq, mul_eq, neg_eq, zero_eq, one_eq]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> ring
  · rintro ⟨x1, x2, x3, x4⟩ ⟨y1, y2, y3, y4⟩
    simp only [gen02, addForm2C, smulForm2C, ofReal2, sdW2, sdW3, acsI, evalForm2C, cAdd, cNeg, cMul, cI, cOfReal, ComplexR.mk.injEq, add_eq, mul_eq, neg_eq, zero_eq, one_eq]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> ring
  · rintro ⟨x1, x2, x3, x4⟩ ⟨y1, y2, y3, y4⟩
    simp only [ofReal2, omegaPrime, acsI, evalForm2C, cAdd, cMul, cOfReal, ComplexR.mk.injEq, add_eq, mul_eq, neg_eq, zero_eq, one_eq]
    refine ⟨?_, ?_⟩ <;> ring

lemma partB2 (R : RingWithHalf) :
     (∀ α : Form2C R, hodgeStarC α = α ↔
       ∃ z20 z02 z11 : ComplexR R,
         α = addForm2C (addForm2C (smulForm2C z20 (gen20 R)) (smulForm2C z02 (gen02 R)))
                       (smulForm2C z11 (ofReal2 (omegaPrime R)))) := by
  have H := H R
  set h := R.half
  rintro ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, ⟨a5, b5⟩, ⟨a6, b6⟩⟩
  constructor
  · intro hs
    simp only [hodgeStarC, Form2C.mk.injEq, cNeg, ComplexR.mk.injEq, neg_eq] at hs
    obtain ⟨⟨r1, r2⟩, ⟨r3, r4⟩, ⟨r5, r6⟩, -, -, -⟩ := hs
    rw [neg_eq_iff_eq_neg] at r3 r4
    subst r1 r2 r3 r4 r5 r6
    refine ⟨⟨h * (a2 + b4), h * (b2 - a4)⟩, ⟨h * (a2 - b4), h * (b2 + a4)⟩, ⟨a6, b6⟩, ?_⟩
    simp only [addForm2C, smulForm2C, gen20, gen02, ofReal2, sdW2, sdW3, omegaPrime,
      Form2C.mk.injEq, cAdd, cNeg, cMul, cI, cOfReal, ComplexR.mk.injEq, add_eq, mul_eq, neg_eq, zero_eq, one_eq]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      first
        | ring1
        | linear_combination (-a2) * H
        | linear_combination (-b2) * H
        | linear_combination (-a4) * H
        | linear_combination (-b4) * H
        | linear_combination (-a6) * H
        | linear_combination (-b6) * H
        | linear_combination (a2) * H
        | linear_combination (b2) * H
  · rintro ⟨z20, z02, z11, hz⟩
    simp only [addForm2C, smulForm2C, gen20, gen02, ofReal2, sdW2, sdW3, omegaPrime,
      Form2C.mk.injEq, cAdd, cNeg, cMul, cI, cOfReal, ComplexR.mk.injEq, add_eq, mul_eq, neg_eq, zero_eq, one_eq] at hz
    obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := hz
    simp only [hodgeStarC, Form2C.mk.injEq, cNeg, ComplexR.mk.injEq, neg_eq] <;>
    and_intros <;> first | trivial | ring1

lemma partB3 (R : RingWithHalf) :
     (∀ α : Form2C R, hodgeStarC α = negForm2C α ↔
       IsType11 α ∧ inner2C α (ofReal2 (omegaPrime R)) = cOfReal R.zero) := by
  rintro ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, ⟨a5, b5⟩, ⟨a6, b6⟩⟩
  constructor
  · intro hs
    simp only [hodgeStarC, negForm2C, Form2C.mk.injEq, cNeg, ComplexR.mk.injEq, neg_eq] at hs
    obtain ⟨⟨r1, r2⟩, ⟨r3, r4⟩, ⟨r5, r6⟩, -, -, -⟩ := hs
    rw [neg_inj] at r3 r4
    subst r1 r2 r3 r4 r5 r6
    refine ⟨?_, ?_⟩
    · rintro ⟨x1, x2, x3, x4⟩ ⟨y1, y2, y3, y4⟩
      simp only [acsI, evalForm2C, cAdd, cMul, cOfReal, ComplexR.mk.injEq, add_eq, mul_eq, neg_eq, zero_eq]
      refine ⟨?_, ?_⟩ <;> ring
    · simp only [inner2C, ofReal2, omegaPrime, cAdd, cMul, cOfReal, ComplexR.mk.injEq, add_eq, mul_eq, neg_eq, zero_eq, one_eq]
      refine ⟨?_, ?_⟩ <;> ring
  · rintro ⟨h11, hin⟩
    have k1 := h11 ⟨1, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩
    have k2 := h11 ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 1⟩
    simp only [acsI, evalForm2C, cAdd, cMul, cOfReal, ComplexR.mk.injEq, add_eq, mul_eq, neg_eq, zero_eq] at k1 k2
    simp only [inner2C, ofReal2, omegaPrime, cAdd, cMul, cOfReal, ComplexR.mk.injEq, add_eq, mul_eq, neg_eq, zero_eq, one_eq] at hin
    obtain ⟨k1, k1'⟩ := k1
    obtain ⟨k2, k2'⟩ := k2
    obtain ⟨k3, k3'⟩ := hin
    ring_nf at k1 k1' k2 k2' k3 k3'
    simp only [hodgeStarC, negForm2C, Form2C.mk.injEq, cNeg, ComplexR.mk.injEq, neg_eq] <;>
    and_intros <;>
    first
      | trivial
      | linear_combination k1 | linear_combination -k1
      | linear_combination k1' | linear_combination -k1'
      | linear_combination k2 | linear_combination -k2
      | linear_combination k2' | linear_combination -k2'
      | linear_combination k3 | linear_combination -k3
      | linear_combination k3'


lemma partC1 (R : RingWithHalf) :
    ∀ η : Form3 R, ∃ η21 η12 : Form3C R,
       ofReal3 η = addForm3C η21 η12 ∧
       IsType21 η21 ∧
       IsType12 η12 ∧
       η12 = conjForm3C η21 ∧
       ∀ η21' η12' : Form3C R,
         ofReal3 η = addForm3C η21' η12' → IsType21 η21' → IsType12 η12' →
         η21' = η21 ∧ η12' = η12 := by
  have H := H R
  set h := R.half
  rintro ⟨e1, e2, e3, e4⟩
  refine ⟨⟨⟨h*e1, -(h*e2)⟩, ⟨h*e2, h*e1⟩, ⟨h*e3, -(h*e4)⟩, ⟨h*e4, h*e3⟩⟩,
    ⟨⟨h*e1, h*e2⟩, ⟨h*e2, -(h*e1)⟩, ⟨h*e3, h*e4⟩, ⟨h*e4, -(h*e3)⟩⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ofReal3, addForm3C, Form3C.mk.injEq, cAdd, cOfReal, ComplexR.mk.injEq, add_eq, zero_eq] <;>
    and_intros <;>
    first
      | trivial
      | ring1
      | linear_combination (-(e1)) * H
      | linear_combination (-(e2)) * H
      | linear_combination (-(e3)) * H
      | linear_combination (-(e4)) * H
  · simp only [IsType21, opJ3, smulForm3C, cNeg, cMul, cI, add_eq, mul_eq, neg_eq, zero_eq, one_eq, zero_mul, one_mul, zero_add, mul_neg, neg_neg, neg_zero]
  · simp only [IsType12, opJ3, smulForm3C, cNeg, cMul, cI, add_eq, mul_eq, neg_eq, zero_eq, one_eq, zero_mul, one_mul, zero_add, neg_mul, mul_neg, neg_neg, neg_zero]
  · simp only [conjForm3C, cConj, neg_eq, neg_neg]
  · rintro ⟨⟨A1, A1'⟩, ⟨A2, A2'⟩, ⟨A3, A3'⟩, ⟨A4, A4'⟩⟩
      ⟨⟨B1, B1'⟩, ⟨B2, B2'⟩, ⟨B3, B3'⟩, ⟨B4, B4'⟩⟩ hs h21 h12
    simp only [ofReal3, addForm3C, IsType21, IsType12, opJ3, smulForm3C, Form3C.mk.injEq, cAdd, cNeg, cMul, cI, cOfReal, ComplexR.mk.injEq, add_eq, mul_eq, neg_eq, zero_eq, one_eq, zero_mul, one_mul, zero_add, neg_mul, neg_neg, neg_zero] at hs h21 h12
    obtain ⟨⟨rfl, k1⟩, ⟨rfl, k2⟩, ⟨rfl, k3⟩, ⟨rfl, k4⟩⟩ := hs
    obtain ⟨⟨r1, r2⟩, -, ⟨r3, r4⟩, -⟩ := h21
    obtain ⟨⟨s1, s2⟩, -, ⟨s3, s4⟩, -⟩ := h12
    subst r1 r2 r3 r4 s1 s2 s3 s4
    have t1 : B2 = -A1' := by first | linear_combination k1 | linear_combination -k1
    have t2 : B1 = A2' := by first | linear_combination k2
    have t3 : B4 = -A3' := by first | linear_combination k3 | linear_combination -k3
    have t4 : B3 = A4' := by first | linear_combination k4
    subst t1 t2 t3 t4
    simp only [Form3C.mk.injEq, ComplexR.mk.injEq] <;>
    and_intros <;>
    first
      | trivial
      | ring1
      | linear_combination (-(B1)) * H
      | linear_combination (-(A1')) * H
      | linear_combination (-(B3)) * H
      | linear_combination (-(A3')) * H
      | linear_combination (B1) * H
      | linear_combination (A1') * H
      | linear_combination (B3) * H
      | linear_combination (A3') * H

lemma partC2 (R : RingWithHalf) :
    (∀ η : Form3 R, IsType21 (ofReal3 η) ↔ η = zeroForm3 R) ∧
     (∃ invL : Form3 R → Vec4 R,
       (∀ α : Vec4 R, invL (wedge12 α (omegaPrime R)) = α) ∧
       (∀ η : Form3 R, wedge12 (invL η) (omegaPrime R) = η)) ∧
     (∀ α : Vec4 R,
       let w21 := wedge12C (form1Part10 α) (ofReal2 (omegaPrime R))
       let w12 := wedge12C (form1Part01 α) (ofReal2 (omegaPrime R))
       ofReal3 (wedge12 α (omegaPrime R)) = addForm3C w21 w12 ∧
       IsType21 w21 ∧
       IsType12 w12 ∧
       w12 = conjForm3C w21) := by
  have H := H R
  refine ⟨?_, ⟨fun η => ⟨η.c134, η.c234, η.c123, η.c124⟩, ?_, ?_⟩, ?_⟩
  · rintro ⟨e1, e2, e3, e4⟩
    constructor
    · intro hh
      simp only [ofReal3, IsType21, opJ3, smulForm3C, Form3C.mk.injEq, cNeg, cMul, cI, cOfReal, ComplexR.mk.injEq, add_eq, mul_eq, neg_eq, zero_eq, one_eq, zero_mul, one_mul, zero_add, add_zero, neg_zero, mul_zero] at hh
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, ⟨h7, h8⟩⟩ := hh
      simp only [zeroForm3, Form3.mk.injEq, zero_eq] <;>
      and_intros <;>
      first
        | linear_combination h1 | linear_combination -h1
        | linear_combination h2 | linear_combination -h2
        | linear_combination h3 | linear_combination -h3
        | linear_combination h4 | linear_combination -h4
        | linear_combination h5 | linear_combination -h5
        | linear_combination h6 | linear_combination -h6
    · intro hh
      simp only [zeroForm3, Form3.mk.injEq, zero_eq] at hh
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hh
      simp only [ofReal3, IsType21, opJ3, smulForm3C, cNeg, cMul, cI, cOfReal, add_eq, mul_eq, neg_eq, zero_eq, one_eq, add_zero, neg_zero, mul_zero]
  · rintro ⟨a1, a2, a3, a4⟩
    simp only [wedge12, omegaPrime, add_eq, mul_eq, neg_eq, zero_eq, one_eq, zero_add, add_zero, neg_zero, mul_zero, mul_one]
  · rintro ⟨e1, e2, e3, e4⟩
    simp only [wedge12, omegaPrime, add_eq, mul_eq, neg_eq, zero_eq, one_eq, zero_add, add_zero, neg_zero, mul_zero, mul_one]
  · rintro ⟨a1, a2, a3, a4⟩
    simp only [wedge12C, form1Part10, form1Part01, ofReal2, omegaPrime, wedge12, ofReal3, addForm3C, IsType21, IsType12, opJ3, smulForm3C, conjForm3C, Form3C.mk.injEq, cAdd, cNeg, cMul, cConj, cI, cOfReal, ComplexR.mk.injEq, add_eq, mul_eq, neg_eq, zero_eq, one_eq, zero_mul, one_mul, zero_add, add_zero, neg_mul, mul_neg, neg_neg, neg_zero, mul_zero, mul_one] <;>
    and_intros <;>
    first
      | trivial
      | ring1
      | linear_combination (-(a1)) * H
      | linear_combination (-(a2)) * H
      | linear_combination (-(a3)) * H
      | linear_combination (-(a4)) * H

lemma partD (R : RingWithHalf) :
    (∀ p q : Vec4 R, ∃ pN pE : Vec4 R,
       p = add4 pN pE ∧
       q = add4 (neg4 (acsI pN)) (acsI pE) ∧
       R.add (inner4 pN pE) (inner4 (neg4 (acsI pN)) (acsI pE)) = R.zero ∧
       altTangential pN (neg4 (acsI pN)) = zeroForm3 R ∧
       altTangential p q = altTangential pE (acsI pE) ∧
       ∀ r : Vec4 R,
         altSelfDual r p q = addForm3 (wedge12 r (omegaPrime R)) (altTangential pE (acsI pE))) ∧
     (∃ invExt : Form3 R → Vec4 R,
       (∀ p : Vec4 R, invExt (altTangential p (acsI p)) = p) ∧
       (∀ η : Form3 R, altTangential (invExt η) (acsI (invExt η)) = η)) := by
  have H := H R
  set h := R.half
  refine ⟨?_, ⟨fun η => ⟨-(h * η.c124), -(h * η.c123), h * η.c234, h * η.c134⟩, ?_, ?_⟩⟩
  · rintro ⟨p1, p2, p3, p4⟩ ⟨q1, q2, q3, q4⟩
    have hA : altTangential ⟨p1, p2, p3, p4⟩ ⟨q1, q2, q3, q4⟩ =
        altTangential ⟨h*(p1 + q2), h*(p2 - q1), h*(p3 + q4), h*(p4 - q3)⟩
          (acsI ⟨h*(p1 + q2), h*(p2 - q1), h*(p3 + q4), h*(p4 - q3)⟩) := by
      simp only [altTangential, addForm3, wedge12, sdW2, sdW3, acsI, Form3.mk.injEq, add_eq, mul_eq, neg_eq, zero_eq, one_eq, zero_add, add_zero, mul_neg, neg_neg, neg_zero, mul_zero, mul_one] <;>
      and_intros <;>
      first
        | trivial
        | ring1
        | linear_combination (-(p2 - q1)) * H
        | linear_combination (-(p1 + q2)) * H
        | linear_combination (-(p4 - q3)) * H
        | linear_combination (-(p3 + q4)) * H
        | linear_combination (-(p2 + q1)) * H
        | linear_combination (-(p1 - q2)) * H
        | linear_combination (-(p4 + q3)) * H
        | linear_combination (-(p3 - q4)) * H
        | linear_combination (p2 - q1) * H
        | linear_combination (p1 + q2) * H
    refine ⟨⟨h*(p1 - q2), h*(p2 + q1), h*(p3 - q4), h*(p4 + q3)⟩,
      ⟨h*(p1 + q2), h*(p2 - q1), h*(p3 + q4), h*(p4 - q3)⟩, ?_, ?_, ?_, ?_, hA, ?_⟩
    · simp only [add4, Vec4.mk.injEq, add_eq] <;>
      and_intros <;>
      first
        | trivial
        | ring1
        | linear_combination (-(p1)) * H
        | linear_combination (-(p2)) * H
        | linear_combination (-(p3)) * H
        | linear_combination (-(p4)) * H
    · simp only [add4, neg4, acsI, Vec4.mk.injEq, add_eq, neg_eq, neg_neg] <;>
      and_intros <;>
      first
        | trivial
        | ring1
        | linear_combination (-(q1)) * H
        | linear_combination (-(q2)) * H
        | linear_combination (-(q3)) * H
        | linear_combination (-(q4)) * H
    · simp only [inner4, neg4, acsI, add_eq, mul_eq, neg_eq, zero_eq, neg_mul, mul_neg, neg_neg]
      ring
    · simp only [altTangential, addForm3, wedge12, sdW2, sdW3, acsI, neg4, zeroForm3,
        Form3.mk.injEq, add_eq, mul_eq, neg_eq, zero_eq, one_eq, zero_add, add_zero, mul_neg, neg_neg, neg_zero, mul_zero, mul_one] <;>
      and_intros <;> first | trivial | ring1
    · intro r
      rw [altSelfDual, hA]
  · rintro ⟨p1, p2, p3, p4⟩
    simp only [altTangential, addForm3, wedge12, sdW2, sdW3, acsI, Vec4.mk.injEq, add_eq, mul_eq, neg_eq, zero_eq, one_eq, zero_add, add_zero, mul_neg, neg_neg, neg_zero, mul_zero, mul_one] <;>
    and_intros <;>
    first
      | trivial
      | ring1
      | linear_combination (-(p1)) * H
      | linear_combination (-(p2)) * H
      | linear_combination (-(p3)) * H
      | linear_combination (-(p4)) * H
      | linear_combination (p1) * H
      | linear_combination (p2) * H
      | linear_combination (p3) * H
      | linear_combination (p4) * H
  · rintro ⟨e1, e2, e3, e4⟩
    simp only [altTangential, addForm3, wedge12, sdW2, sdW3, acsI, Form3.mk.injEq, add_eq, mul_eq, neg_eq, zero_eq, one_eq, zero_add, add_zero, mul_neg, neg_neg, neg_zero, mul_zero, mul_one] <;>
    and_intros <;>
    first
      | trivial
      | ring1
      | linear_combination (-(e1)) * H
      | linear_combination (-(e2)) * H
      | linear_combination (-(e3)) * H
      | linear_combination (-(e4)) * H
      | linear_combination (e1) * H
      | linear_combination (e2) * H
      | linear_combination (e3) * H
      | linear_combination (e4) * H

end OMA.P_mo_275100

open OMA.P_mo_275100 in
/-- Build a CommRing on the carrier, then every part is componentwise ring arithmetic using 2·half = 1. -/
theorem OMA.solution : type_of% @OMA.S_mo_275100.main := by
  intro R
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := partB R
  obtain ⟨c1, c2, c3⟩ := partC2 R
  exact ⟨partA R, ⟨b1, b2, b3, b4, b5, b6, partB2 R, partB3 R⟩, ⟨partC1 R, c1, c2, c3⟩, partD R⟩
