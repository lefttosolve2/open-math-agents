import OMAStatements.S_mo_275100
import Mathlib
-- Credit: @pankajarm
namespace OMA.X186w1C

open OMA.S_mo_275100

theorem rAddZero (R : RingWithHalf) (x : R.Carrier) : R.add x R.zero = x := by
  rw [R.add_comm]; exact R.zero_add x

theorem rAddCancel (R : RingWithHalf) (a b c : R.Carrier) (h : R.add a b = R.add a c) : b = c := by
  have h2 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h2
  exact h2

theorem rMulZero (R : RingWithHalf) (x : R.Carrier) : R.mul x R.zero = R.zero := by
  apply rAddCancel R (R.mul x R.zero)
  rw [← R.left_distrib, R.zero_add, rAddZero]

instance instZeroCarrier (R : RingWithHalf) : Zero R.Carrier := ⟨R.zero⟩
instance instOneCarrier (R : RingWithHalf) : One R.Carrier := ⟨R.one⟩
instance instAddCarrier (R : RingWithHalf) : Add R.Carrier := ⟨R.add⟩
instance instNegCarrier (R : RingWithHalf) : Neg R.Carrier := ⟨R.neg⟩
instance instMulCarrier (R : RingWithHalf) : Mul R.Carrier := ⟨R.mul⟩

instance instCommRingCarrier (R : RingWithHalf) : CommRing R.Carrier where
  add := R.add
  zero := R.zero
  neg := R.neg
  mul := R.mul
  one := R.one
  sub := fun x y => R.add x (R.neg y)
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := rAddZero R
  add_comm := R.add_comm
  neg_add_cancel := R.add_left_neg
  sub_eq_add_neg := fun _ _ => rfl
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := fun x => by
    show R.mul x R.one = x
    rw [R.mul_comm]; exact R.one_mul x
  mul_comm := R.mul_comm
  left_distrib := R.left_distrib
  right_distrib := fun x y z => by
    show R.mul (R.add x y) z = R.add (R.mul x z) (R.mul y z)
    rw [R.mul_comm, R.left_distrib, R.mul_comm z x, R.mul_comm z y]
  zero_mul := fun x => by
    show R.mul R.zero x = R.zero
    rw [R.mul_comm]; exact rMulZero R x
  mul_zero := rMulZero R

theorem rAdd (R : RingWithHalf) (x y : R.Carrier) : R.add x y = x + y := rfl
theorem rMul (R : RingWithHalf) (x y : R.Carrier) : R.mul x y = x * y := rfl
theorem rNeg (R : RingWithHalf) (x : R.Carrier) : R.neg x = -x := rfl
theorem rZero (R : RingWithHalf) : R.zero = (0 : R.Carrier) := rfl
theorem rOne (R : RingWithHalf) : R.one = (1 : R.Carrier) := rfl

theorem rHalf (R : RingWithHalf) : (2 : R.Carrier) * R.half = 1 := by
  have h := R.two_mul_half
  rw [rAdd, rMul, rOne] at h
  rw [← h]; norm_num


theorem hcancel (R : RingWithHalf) (x y : R.Carrier) (h : 2 * x = y) : x = R.half * y := by
  rw [← h]; linear_combination (-x) * rHalf R

theorem part1 (R : RingWithHalf) :
    ((∀ ω : Form2 R, hodgeStar (hodgeStar ω) = ω) ∧
     (∀ α β : Form2 R, inner2 (hodgeStar α) β = inner2 α (hodgeStar β)) ∧
     (∀ ω : Form2 R, ∃ ωp ωm : Form2 R,
       ω = addForm2 ωp ωm ∧
       hodgeStar ωp = ωp ∧
       hodgeStar ωm = negForm2 ωm ∧
       inner2 ωp ωm = R.zero ∧
       ∀ ωp' ωm' : Form2 R,
         ω = addForm2 ωp' ωm' → hodgeStar ωp' = ωp' → hodgeStar ωm' = negForm2 ωm' →
         ωp' = ωp ∧ ωm' = ωm)) := by
  have h2 := rHalf R
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b, c, d, e, f⟩
    simp only [hodgeStar, rNeg, neg_neg]
  · rintro ⟨a, b, c, d, e, f⟩ ⟨a', b', c', d', e', f'⟩
    simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq]
    ring
  · rintro ⟨a, b, c, d, e, f⟩
    refine ⟨⟨R.half * (a + f), R.half * (b - e), R.half * (c + d), R.half * (d + c),
      R.half * (e - b), R.half * (f + a)⟩,
      ⟨R.half * (a - f), R.half * (b + e), R.half * (c - d), R.half * (d - c),
      R.half * (e + b), R.half * (f - a)⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq]
      and_intros <;> (first | ring1 | grind)
    · simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq]
      and_intros <;> (first | ring1 | grind)
    · simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq]
      and_intros <;> (first | ring1 | grind)
    · simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq]
      ring
    · rintro ⟨p1, p2, p3, p4, p5, p6⟩ ⟨m1, m2, m3, m4, m5, m6⟩ heq hp hm
      simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq] at heq hp hm ⊢
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
      obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩ := hp
      obtain ⟨hm1, hm2, hm3, hm4, hm5, hm6⟩ := hm
      subst hp1 hp2 hp3 hm1 hm3
      and_intros <;> grind

theorem part2 (R : RingWithHalf) :
    ((∀ u : Vec4 R, acsI (acsI u) = neg4 u) ∧
     (∀ u v : Vec4 R, inner4 (acsI u) (acsI v) = inner4 u v) ∧
     (∀ u v : Vec4 R, inner4 (acsI u) v = evalForm2 (omegaPrime R) u v) ∧
     IsType20 (gen20 R) ∧
     IsType02 (gen02 R) ∧
     IsType11 (ofReal2 (omegaPrime R)) ∧
     (∀ α : Form2C R, hodgeStarC α = α ↔
       ∃ z20 z02 z11 : ComplexR R,
         α = addForm2C (addForm2C (smulForm2C z20 (gen20 R)) (smulForm2C z02 (gen02 R)))
                       (smulForm2C z11 (ofReal2 (omegaPrime R)))) ∧
     (∀ α : Form2C R, hodgeStarC α = negForm2C α ↔
       IsType11 α ∧ inner2C α (ofReal2 (omegaPrime R)) = cOfReal R.zero)) := by
  have h2 := rHalf R
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u; rfl
  · rintro ⟨u1, u2, u3, u4⟩ ⟨v1, v2, v3, v4⟩
    simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq]
    ring
  · rintro ⟨u1, u2, u3, u4⟩ ⟨v1, v2, v3, v4⟩
    simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq]
    ring
  · rintro ⟨u1, u2, u3, u4⟩ ⟨v1, v2, v3, v4⟩
    simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq]
    and_intros <;> (first | ring1 | grind)
  · rintro ⟨u1, u2, u3, u4⟩ ⟨v1, v2, v3, v4⟩
    simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq]
    and_intros <;> (first | ring1 | grind)
  · rintro ⟨u1, u2, u3, u4⟩ ⟨v1, v2, v3, v4⟩
    simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq]
    and_intros <;> (first | ring1 | grind)
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩⟩
    constructor
    · intro hα
      refine ⟨⟨R.half * (b1 + c2), R.half * (b2 - c1)⟩, ⟨R.half * (b1 - c2), R.half * (b2 + c1)⟩,
        ⟨a1, a2⟩, ?_⟩
      simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq] at hα ⊢
      and_intros <;> (first | ring1 | grind)
    · rintro ⟨⟨x1, x2⟩, ⟨y1, y2⟩, ⟨w1, w2⟩, hα⟩
      simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq] at hα ⊢
      and_intros <;> (first | ring1 | grind)
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩⟩
    constructor
    · intro hα
      simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq] at hα
      constructor
      · rintro ⟨u1, u2, u3, u4⟩ ⟨v1, v2, v3, v4⟩
        simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq]
        and_intros <;> (first | ring1 | grind)
      · simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq]
        and_intros <;> (first | ring1 | grind)
    · rintro ⟨hT, hin⟩
      have t13 := hT ⟨1, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩
      have t14 := hT ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 1⟩
      have t23 := hT ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩
      have t24 := hT ⟨0, 1, 0, 0⟩ ⟨0, 0, 0, 1⟩
      simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq] at t13 t14 t23 t24 hin ⊢
      and_intros <;> (first | ring1 | grind)

theorem part3 (R : RingWithHalf) :
    ((∀ η : Form3 R, ∃ η21 η12 : Form3C R,
       ofReal3 η = addForm3C η21 η12 ∧
       IsType21 η21 ∧
       IsType12 η12 ∧
       η12 = conjForm3C η21 ∧
       ∀ η21' η12' : Form3C R,
         ofReal3 η = addForm3C η21' η12' → IsType21 η21' → IsType12 η12' →
         η21' = η21 ∧ η12' = η12) ∧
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
       w12 = conjForm3C w21)) := by
  have h2 := rHalf R
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b, c, d⟩
    refine ⟨⟨⟨R.half * a, R.half * (-b)⟩, ⟨R.half * b, R.half * a⟩,
        ⟨R.half * c, R.half * (-d)⟩, ⟨R.half * d, R.half * c⟩⟩,
      ⟨⟨R.half * a, R.half * b⟩, ⟨R.half * b, R.half * (-a)⟩,
        ⟨R.half * c, R.half * d⟩, ⟨R.half * d, R.half * (-c)⟩⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq]
      and_intros <;> (first | ring1 | grind)
    · simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq]
      and_intros <;> (first | ring1 | grind)
    · simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq]
      and_intros <;> (first | ring1 | grind)
    · simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq]
      and_intros <;> (first | ring1 | grind)
    · rintro ⟨⟨p1, p2⟩, ⟨p3, p4⟩, ⟨p5, p6⟩, ⟨p7, p8⟩⟩ ⟨⟨q1, q2⟩, ⟨q3, q4⟩, ⟨q5, q6⟩, ⟨q7, q8⟩⟩ heq hp hq
      simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq] at heq hp hq ⊢
      simp only [zero_mul, one_mul, neg_zero, neg_mul, neg_neg, zero_add, add_zero] at heq hp hq
      obtain ⟨⟨rfl, e2⟩, ⟨rfl, e4⟩, ⟨rfl, e6⟩, rfl, e8⟩ := heq
      obtain ⟨⟨hp1, hp2⟩, ⟨hp3, hp4⟩, ⟨hp5, hp6⟩, hp7, hp8⟩ := hp
      obtain ⟨⟨hq1, hq2⟩, ⟨hq3, hq4⟩, ⟨hq5, hq6⟩, hq7, hq8⟩ := hq
      and_intros <;> refine hcancel R _ _ ?_ <;> grind
  · rintro ⟨a, b, c, d⟩
    constructor
    · intro hη
      simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq] at hη ⊢
      and_intros <;> (first | ring1 | grind)
    · intro hη
      simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq] at hη ⊢
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hη
      and_intros <;> (first | ring1 | grind)
  · refine ⟨fun η => ⟨η.c134, η.c234, η.c123, η.c124⟩, ?_, ?_⟩
    · rintro ⟨u1, u2, u3, u4⟩
      simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq]
      and_intros <;> (first | ring1 | grind)
    · rintro ⟨a, b, c, d⟩
      simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq]
      and_intros <;> (first | ring1 | grind)
  · rintro ⟨u1, u2, u3, u4⟩
    simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq]
    and_intros <;> (first | ring1 | grind)

theorem part4 (R : RingWithHalf) :
    ((∀ p q : Vec4 R, ∃ pN pE : Vec4 R,
       p = add4 pN pE ∧
       q = add4 (neg4 (acsI pN)) (acsI pE) ∧
       R.add (inner4 pN pE) (inner4 (neg4 (acsI pN)) (acsI pE)) = R.zero ∧
       altTangential pN (neg4 (acsI pN)) = zeroForm3 R ∧
       altTangential p q = altTangential pE (acsI pE) ∧
       ∀ r : Vec4 R,
         altSelfDual r p q = addForm3 (wedge12 r (omegaPrime R)) (altTangential pE (acsI pE))) ∧
     (∃ invExt : Form3 R → Vec4 R,
       (∀ p : Vec4 R, invExt (altTangential p (acsI p)) = p) ∧
       (∀ η : Form3 R, altTangential (invExt η) (acsI (invExt η)) = η))) := by
  have h2 := rHalf R
  refine ⟨?_, ?_⟩
  · rintro ⟨p1, p2, p3, p4⟩ ⟨q1, q2, q3, q4⟩
    refine ⟨⟨R.half * (p1 - q2), R.half * (p2 + q1), R.half * (p3 - q4), R.half * (p4 + q3)⟩,
      ⟨R.half * (p1 + q2), R.half * (p2 - q1), R.half * (p3 + q4), R.half * (p4 - q3)⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq]
      and_intros <;> (first | ring1 | grind)
    · simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq]
      and_intros <;> (first | ring1 | grind)
    · simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq]
      and_intros <;> (first | ring1 | grind)
    · simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq]
      and_intros <;> (first | ring1 | grind)
    · simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq]
      and_intros <;> (first | ring1 | grind)
    · rintro ⟨r1, r2, r3, r4⟩
      simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq]
      and_intros <;> (first | ring1 | grind)
  · refine ⟨fun η => ⟨-(R.half * η.c124), -(R.half * η.c123), R.half * η.c234, R.half * η.c134⟩,
      ?_, ?_⟩
    · rintro ⟨p1, p2, p3, p4⟩
      simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq]
      and_intros <;> (first | ring1 | grind)
    · rintro ⟨a, b, c, d⟩
      simp only [hodgeStar, inner2, addForm2, negForm2, inner4, add4, neg4, acsI, evalForm2, omegaPrime, sdW2, sdW3, addForm2C, smulForm2C, ofReal2, hodgeStarC, negForm2C, inner2C, evalForm2C, IsType20, IsType02, IsType11, gen20, gen02, zeroForm3, addForm3, addForm3C, smulForm3C, conjForm3C, ofReal3, opJ3, IsType21, IsType12, wedge12, wedge12C, form1Part10, form1Part01, altTangential, altSelfDual, cAdd, cNeg, cMul, cConj, cI, cOfReal, rAdd, rMul, rNeg, rZero, rOne, Form2.mk.injEq, Form2C.mk.injEq, Form3.mk.injEq, Form3C.mk.injEq, ComplexR.mk.injEq, Vec4.mk.injEq, Vec4C.mk.injEq]
      and_intros <;> (first | ring1 | grind)

theorem solution' : type_of% @OMA.S_mo_275100.main :=
  fun R => ⟨part1 R, part2 R, part3 R, part4 R⟩

end OMA.X186w1C

theorem OMA.solution : type_of% @OMA.S_mo_275100.main := OMA.X186w1C.solution'
