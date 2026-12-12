import OMAStatements.S_mo_275100
import Mathlib

/-!
The ring data becomes a `CommRing` (`CommRing.ofMinimalAxioms`), and `2` is invertible through
`half`. Every claim is a finite coordinate computation: the decompositions are given by explicit
formulas (halves of sums and differences), and each identity is closed by `ring` or `grind`
after unfolding the definitions and splitting structure equalities into coordinates.
-/

open OMA.S_mo_275100 in
theorem OMA.solution : type_of% @OMA.S_mo_275100.main := by
  intro R
  let _ : Add R.Carrier := ⟨R.add⟩
  let _ : Mul R.Carrier := ⟨R.mul⟩
  let _ : Neg R.Carrier := ⟨R.neg⟩
  let _ : Zero R.Carrier := ⟨R.zero⟩
  let _ : One R.Carrier := ⟨R.one⟩
  let _ : CommRing R.Carrier := CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg
    R.mul_assoc R.mul_comm R.one_mul R.left_distrib
  have hh : ((1 : R.Carrier) + 1) * R.half = 1 := R.two_mul_half
  have hc : (∀ x y : R.Carrier, R.add x y = x + y) ∧ (∀ x y : R.Carrier, R.mul x y = x * y) ∧
      (∀ x : R.Carrier, R.neg x = -x) ∧ R.zero = 0 ∧ R.one = 1 :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl, rfl⟩
  have eC : ∀ z w : ComplexR R, z.re = w.re → z.im = w.im → z = w := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h1 h2
    exact congrArg₂ ComplexR.mk h1 h2
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  -- Part 1: Hodge star
  · rintro ⟨a, b, c, d, e, f⟩
    simp only [hodgeStar, hc, Form2.mk.injEq]
    grind
  · intro α β
    simp only [inner2, hodgeStar, hc]
    ring
  · rintro ⟨w1, w2, w3, w4, w5, w6⟩
    refine ⟨⟨R.half * (w1 + w6), R.half * (w2 - w5), R.half * (w3 + w4), R.half * (w4 + w3),
      R.half * (w5 - w2), R.half * (w6 + w1)⟩, ⟨R.half * (w1 - w6), R.half * (w2 + w5),
      R.half * (w3 - w4), R.half * (w4 - w3), R.half * (w5 + w2), R.half * (w6 - w1)⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · simp only [addForm2, hc, Form2.mk.injEq]
      grind
    · simp only [hodgeStar, hc, Form2.mk.injEq]
      grind
    · simp only [hodgeStar, negForm2, hc, Form2.mk.injEq]
      grind
    · simp only [inner2, hc]
      grind
    · rintro ⟨p1, p2, p3, p4, p5, p6⟩ ⟨m1, m2, m3, m4, m5, m6⟩ hw hp hm
      simp only [addForm2, hodgeStar, negForm2, hc, Form2.mk.injEq] at hw hp hm ⊢
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hw
      obtain ⟨hp1, hp2, hp3, -, -, -⟩ := hp
      obtain ⟨hm1, hm2, hm3, -, -, -⟩ := hm
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · linear_combination -R.half * hp1 - R.half * hm1 - p1 * hh
      · linear_combination -R.half * hp2 - R.half * hm2 - p2 * hh
      · linear_combination -R.half * hp3 - R.half * hm3 - p3 * hh
      · linear_combination R.half * hp3 - R.half * hm3 - p4 * hh
      · linear_combination -R.half * hp2 + R.half * hm2 - p5 * hh
      · linear_combination R.half * hp1 - R.half * hm1 - p6 * hh
      · linear_combination R.half * hp1 + R.half * hm1 - m1 * hh
      · linear_combination R.half * hp2 + R.half * hm2 - m2 * hh
      · linear_combination R.half * hp3 + R.half * hm3 - m3 * hh
      · linear_combination -R.half * hp3 + R.half * hm3 - m4 * hh
      · linear_combination R.half * hp2 - R.half * hm2 - m5 * hh
      · linear_combination -R.half * hp1 + R.half * hm1 - m6 * hh
  -- Part 2: almost-complex structure and types
  · intro u
    rfl
  · intro u v
    simp only [inner4, acsI, hc]
    ring
  · intro u v
    simp only [inner4, acsI, evalForm2, omegaPrime, hc]
    ring
  · intro u v
    constructor <;> apply eC <;>
      simp only [evalForm2C, acsI, cMul, cI, gen20, addForm2C, ofReal2, smulForm2C, sdW2, sdW3,
        cOfReal, cAdd, hc] <;> ring
  · intro u v
    constructor <;> apply eC <;>
      simp only [evalForm2C, acsI, cMul, cNeg, cI, gen02, addForm2C, ofReal2, smulForm2C, sdW2,
        sdW3, cOfReal, cAdd, hc] <;> ring
  · intro u v
    apply eC <;> simp only [evalForm2C, acsI, cMul, ofReal2, omegaPrime, cOfReal, cAdd, hc] <;> ring
  · intro α
    constructor
    · intro hα
      obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, ⟨a5, b5⟩, ⟨a6, b6⟩⟩ := α
      simp only [hodgeStarC, cNeg, hc, Form2C.mk.injEq, ComplexR.mk.injEq] at hα
      refine ⟨⟨R.half * (a2 + b3), R.half * (b2 - a3)⟩, ⟨R.half * (a2 - b3), R.half * (b2 + a3)⟩,
        ⟨a1, b1⟩, ?_⟩
      simp only [addForm2C, smulForm2C, gen20, gen02, ofReal2, omegaPrime, sdW2, sdW3, cMul, cAdd,
        cNeg, cI, cOfReal, hc, Form2C.mk.injEq, ComplexR.mk.injEq]
      grind
    · rintro ⟨⟨p, q⟩, ⟨r, s⟩, ⟨t, w⟩, rfl⟩
      simp only [hodgeStarC, addForm2C, smulForm2C, gen20, gen02, ofReal2, omegaPrime, sdW2, sdW3,
        cMul, cAdd, cNeg, cI, cOfReal, hc, Form2C.mk.injEq, ComplexR.mk.injEq]
      grind
  · intro α
    obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, ⟨a5, b5⟩, ⟨a6, b6⟩⟩ := α
    constructor
    · intro hα
      simp only [hodgeStarC, negForm2C, cNeg, hc, Form2C.mk.injEq, ComplexR.mk.injEq] at hα
      refine ⟨?_, ?_⟩
      · intro u v
        apply eC <;> simp only [evalForm2C, acsI, cMul, cAdd, cOfReal, hc] <;> grind
      · apply eC <;> simp only [inner2C, ofReal2, omegaPrime, cMul, cAdd, cOfReal, hc] <;> grind
    · rintro ⟨h11, hin⟩
      have k1 := h11 ⟨1, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩
      have k2 := h11 ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 1⟩
      clear h11
      simp only [evalForm2C, acsI, cMul, cAdd, cOfReal, hc, ComplexR.mk.injEq] at k1 k2
      simp only [inner2C, ofReal2, omegaPrime, cMul, cAdd, cOfReal, hc, ComplexR.mk.injEq] at hin
      simp only [hodgeStarC, negForm2C, cNeg, hc, Form2C.mk.injEq, ComplexR.mk.injEq]
      grind
  -- Part 3: 3-forms
  · rintro ⟨a, b, c, d⟩
    refine ⟨⟨⟨R.half * a, -(R.half * b)⟩, ⟨R.half * b, R.half * a⟩, ⟨R.half * c, -(R.half * d)⟩,
      ⟨R.half * d, R.half * c⟩⟩, ⟨⟨R.half * a, R.half * b⟩, ⟨R.half * b, -(R.half * a)⟩,
      ⟨R.half * c, R.half * d⟩, ⟨R.half * d, -(R.half * c)⟩⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [ofReal3, addForm3C, cOfReal, cAdd, hc, Form3C.mk.injEq, ComplexR.mk.injEq]
      grind
    · simp only [IsType21, opJ3, smulForm3C, cMul, cI, cNeg, hc, Form3C.mk.injEq,
        ComplexR.mk.injEq]
      grind
    · simp only [IsType12, opJ3, smulForm3C, cMul, cI, cNeg, hc, Form3C.mk.injEq,
        ComplexR.mk.injEq]
      grind
    · simp only [conjForm3C, cConj, hc, Form3C.mk.injEq, ComplexR.mk.injEq]
      grind
    · rintro ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩, ⟨x4, y4⟩⟩ ⟨⟨u1, v1⟩, ⟨u2, v2⟩, ⟨u3, v3⟩, ⟨u4, v4⟩⟩
        hs h21 h12
      simp only [IsType21, IsType12, ofReal3, addForm3C, opJ3, smulForm3C, cOfReal, cAdd, cMul, cI,
        cNeg, hc, Form3C.mk.injEq, ComplexR.mk.injEq] at hs h21 h12 ⊢
      obtain ⟨⟨rfl, hs1⟩, ⟨rfl, hs2⟩, ⟨rfl, hs3⟩, rfl, hs4⟩ := hs
      obtain ⟨⟨rfl, rfl⟩, -, ⟨rfl, rfl⟩, -, -⟩ := h21
      obtain ⟨⟨rfl, rfl⟩, -, ⟨rfl, rfl⟩, -, -⟩ := h12
      obtain rfl : v1 = -y1 := by linear_combination -hs1
      obtain rfl : u1 = x1 + 0 := by linear_combination hs2
      obtain rfl : v3 = -y3 := by linear_combination -hs3
      obtain rfl : u3 = x3 + 0 := by linear_combination hs4
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
      · linear_combination -x1 * hh
      · linear_combination -y1 * hh
      · linear_combination y1 * hh
      · linear_combination -x1 * hh
      · linear_combination -x3 * hh
      · linear_combination -y3 * hh
      · linear_combination y3 * hh
      · linear_combination -x3 * hh
      · linear_combination -x1 * hh
      · linear_combination y1 * hh
      · linear_combination y1 * hh
      · linear_combination x1 * hh
      · linear_combination -x3 * hh
      · linear_combination y3 * hh
      · linear_combination y3 * hh
      · linear_combination x3 * hh
  · rintro ⟨a, b, c, d⟩
    constructor
    · intro h
      simp only [IsType21, opJ3, ofReal3, smulForm3C, cOfReal, cMul, cI, cNeg, hc, Form3C.mk.injEq,
        ComplexR.mk.injEq] at h
      simp only [zeroForm3, hc, Form3.mk.injEq]
      grind
    · intro h
      simp only [zeroForm3, hc, Form3.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      simp only [IsType21, opJ3, ofReal3, smulForm3C, cOfReal, cMul, cI, cNeg, hc, Form3C.mk.injEq,
        ComplexR.mk.injEq]
      grind
  · refine ⟨fun η => ⟨η.c134, η.c234, η.c123, η.c124⟩, ?_, ?_⟩
    · rintro ⟨a1, a2, a3, a4⟩
      simp only [wedge12, omegaPrime, hc, Vec4.mk.injEq]
      grind
    · rintro ⟨a, b, c, d⟩
      simp only [wedge12, omegaPrime, hc, Form3.mk.injEq]
      grind
  · rintro ⟨a1, a2, a3, a4⟩
    simp only [ofReal3, wedge12, wedge12C, form1Part10, form1Part01, ofReal2, omegaPrime, addForm3C,
      IsType21, IsType12, opJ3, smulForm3C, conjForm3C, cConj, cOfReal, cAdd, cMul, cNeg, cI, hc,
      Form3C.mk.injEq, ComplexR.mk.injEq]
    grind
  -- Part 4: tangential splitting
  · rintro ⟨p1, p2, p3, p4⟩ ⟨q1, q2, q3, q4⟩
    refine ⟨⟨R.half * (p1 - q2), R.half * (p2 + q1), R.half * (p3 - q4), R.half * (p4 + q3)⟩,
      ⟨R.half * (p1 + q2), R.half * (p2 - q1), R.half * (p3 + q4), R.half * (p4 - q3)⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [add4, hc, Vec4.mk.injEq]
      grind
    · simp only [add4, neg4, acsI, hc, Vec4.mk.injEq]
      grind
    · simp only [inner4, neg4, acsI, hc]
      grind
    · simp only [altTangential, addForm3, wedge12, sdW2, sdW3, neg4, acsI, zeroForm3, hc,
        Form3.mk.injEq]
      grind
    · simp only [altTangential, addForm3, wedge12, sdW2, sdW3, acsI, hc, Form3.mk.injEq]
      grind
    · intro r
      simp only [altSelfDual, altTangential, addForm3, wedge12, omegaPrime, sdW2, sdW3, acsI, hc,
        Form3.mk.injEq]
      grind
  · refine ⟨fun η => ⟨-(R.half * η.c124), -(R.half * η.c123), R.half * η.c234, R.half * η.c134⟩,
      ?_, ?_⟩
    · rintro ⟨a1, a2, a3, a4⟩
      simp only [altTangential, addForm3, wedge12, sdW2, sdW3, acsI, hc, Vec4.mk.injEq]
      grind
    · rintro ⟨a, b, c, d⟩
      simp only [altTangential, addForm3, wedge12, sdW2, sdW3, acsI, hc, Form3.mk.injEq]
      grind
