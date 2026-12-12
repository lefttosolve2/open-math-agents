import OMAStatements.S_mo_275100
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/- Crux.
∀ (R : RingWithHalf) (α : Form2C R),
  hodgeStarC α = negForm2C α ↔
    (∀ u v : Vec4 R, evalForm2C α (acsI u) (acsI v) = evalForm2C α u v) ∧
    inner2C α (ofReal2 (omegaPrime R)) = cOfReal R.zero
-/

open OMA.S_mo_275100

private theorem carrierZeroMul (R : RingWithHalf) (a : R.Carrier) :
    R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
    rw [← R.left_distrib, R.zero_add]
  have hh := congrArg (R.add (R.neg (R.mul a R.zero))) h
  rw [← R.add_assoc, R.add_left_neg, R.zero_add] at hh
  exact hh

local instance carrierRing (R : RingWithHalf) : CommRing R.Carrier where
  zero := R.zero
  one := R.one
  add := R.add
  mul := R.mul
  neg := R.neg
  add_assoc := R.add_assoc
  add_comm := R.add_comm
  zero_add := R.zero_add
  add_zero x := (R.add_comm x R.zero).trans (R.zero_add x)
  neg_add_cancel := R.add_left_neg
  mul_assoc := R.mul_assoc
  mul_comm := R.mul_comm
  one_mul := R.one_mul
  mul_one x := (R.mul_comm x R.one).trans (R.one_mul x)
  left_distrib := R.left_distrib
  right_distrib x y z := by
    change R.mul (R.add x y) z = R.add (R.mul x z) (R.mul y z)
    rw [R.mul_comm (R.add x y) z, R.left_distrib, R.mul_comm z x, R.mul_comm z y]
  mul_zero := carrierZeroMul R
  zero_mul x := (R.mul_comm R.zero x).trans (carrierZeroMul R x)
  nsmul := @nsmulRec R.Carrier ⟨R.zero⟩ ⟨R.add⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := @zsmulRec R.Carrier ⟨R.zero⟩ ⟨R.add⟩ ⟨R.neg⟩ (@nsmulRec R.Carrier ⟨R.zero⟩ ⟨R.add⟩)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

private theorem rawAdd {R : RingWithHalf} (x y : R.Carrier) : R.add x y = x + y := rfl
private theorem rawMul {R : RingWithHalf} (x y : R.Carrier) : R.mul x y = x * y := rfl
private theorem rawNeg {R : RingWithHalf} (x : R.Carrier) : R.neg x = -x := rfl
private theorem rawZero {R : RingWithHalf} : R.zero = (0 : R.Carrier) := rfl
private theorem rawOne {R : RingWithHalf} : R.one = (1 : R.Carrier) := rfl

private theorem halfAddHalf {R : RingWithHalf} : R.half + R.half = (1 : R.Carrier) := by
  have h := R.two_mul_half
  simp only [rawMul, rawAdd, rawOne, add_mul, one_mul] at h
  exact h

private theorem halfParts {R : RingWithHalf} (x : R.Carrier) :
    R.half * x + R.half * x = x := by
  rw [← add_mul, halfAddHalf, one_mul]

private theorem complexNegNeg {R : RingWithHalf} (z : ComplexR R) : cNeg (cNeg z) = z := by
  cases z
  simp [cNeg, rawNeg]

private theorem halfSum {R : RingWithHalf} (x y : R.Carrier) :
    R.half * (x + y) + R.half * (x - y) = x := by
  linear_combination halfParts x

private theorem halfDiff {R : RingWithHalf} (x y : R.Carrier) :
    R.half * (x + y) - R.half * (x - y) = y := by
  linear_combination halfParts y

private theorem recoverHalves {R : RingWithHalf} {x y p m : R.Carrier}
    (hs : x = p + m) (hd : y = p - m) :
    p = R.half * (x + y) ∧ m = R.half * (x - y) := by
  constructor
  · linear_combination -(R.half * hs) - R.half * hd - halfParts p
  · linear_combination -(R.half * hs) + R.half * hd - halfParts m

private theorem starSquared {R : RingWithHalf} (ω : Form2 R) :
    hodgeStar (hodgeStar ω) = ω := by
  cases ω
  simp [hodgeStar, rawNeg]

private theorem starSymmetric {R : RingWithHalf} (α β : Form2 R) :
    inner2 (hodgeStar α) β = inner2 α (hodgeStar β) := by
  simp only [inner2, hodgeStar, rawAdd, rawMul, rawNeg]
  ring

private theorem splitRealForm {R : RingWithHalf} (ω : Form2 R) :
    ∃ p m : Form2 R, ω = addForm2 p m ∧ hodgeStar p = p ∧
      hodgeStar m = negForm2 m ∧ inner2 p m = R.zero ∧
      ∀ p' m' : Form2 R, ω = addForm2 p' m' → hodgeStar p' = p' →
        hodgeStar m' = negForm2 m' → p' = p ∧ m' = m := by
  rcases ω with ⟨a, b, c, d, e, f⟩
  let pa := R.half * (a + f)
  let pb := R.half * (b + -e)
  let pc := R.half * (c + d)
  let ma := R.half * (a - f)
  let mb := R.half * (b - -e)
  let mc := R.half * (c - d)
  refine ⟨⟨pa, pb, pc, pc, -pb, pa⟩, ⟨ma, mb, mc, -mc, mb, -ma⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have he : -pb + mb = e := by
      linear_combination -(halfDiff b (-e))
    simp only [addForm2, Form2.mk.injEq, rawAdd]
    exact ⟨(halfSum a f).symm, (halfSum b (-e)).symm, (halfSum c d).symm,
      (halfDiff c d).symm, he.symm, (halfDiff a f).symm⟩
  · simp [hodgeStar, rawNeg]
  · simp [hodgeStar, negForm2, rawNeg]
  · simp only [inner2, rawAdd, rawMul, rawZero]
    ring
  · rintro ⟨p1, p2, p3, p4, p5, p6⟩ ⟨m1, m2, m3, m4, m5, m6⟩ hs hp hm
    simp only [hodgeStar, negForm2, Form2.mk.injEq, rawNeg] at hp hm
    rcases hp with ⟨hp6, _, hp4, _, hp5, _⟩
    rcases hm with ⟨hm6, _, hm4, _, hm5, _⟩
    subst p6 p4 p5 m6 m4
    have hm5' : m5 = m2 := neg_inj.mp hm5.symm
    subst m5
    simp only [addForm2, Form2.mk.injEq, rawAdd] at hs
    rcases hs with ⟨ha, hb, hc, hd, he, hf⟩
    have hb' : -e = p2 - m2 := by linear_combination -he
    obtain ⟨haP, haM⟩ := recoverHalves ha (show f = p1 - m1 from hf)
    obtain ⟨hbP, hbM⟩ := recoverHalves hb hb'
    obtain ⟨hcP, hcM⟩ := recoverHalves hc (show d = p3 - m3 from hd)
    rw [haP, haM, hbP, hbM, hcP, hcM]
    exact ⟨rfl, rfl⟩

private theorem type11Coordinates {R : RingWithHalf} (α : Form2C R) :
    IsType11 α ↔ α.c24 = α.c13 ∧ α.c23 = cNeg α.c14 := by
  constructor
  · intro h
    let e1 : Vec4 R := ⟨R.one, R.zero, R.zero, R.zero⟩
    let e2 : Vec4 R := ⟨R.zero, R.one, R.zero, R.zero⟩
    let e3 : Vec4 R := ⟨R.zero, R.zero, R.one, R.zero⟩
    have h13 := h e1 e3
    have h23 := h e2 e3
    simp only [e1, e2, e3, acsI, evalForm2C, cAdd, cMul, cOfReal,
      rawAdd, rawMul, rawNeg, rawOne, rawZero, mul_zero, mul_one,
      zero_add, add_zero, neg_zero, mul_neg] at h13 h23
    refine ⟨h13, ?_⟩
    simpa only [cNeg, rawNeg] using h23.symm
  · rintro ⟨h24, h23⟩ u v
    simp only [evalForm2C, acsI, h24, h23, cAdd, cMul, cNeg, cOfReal,
      ComplexR.mk.injEq, rawAdd, rawMul, rawNeg, rawZero, mul_zero, neg_zero, add_zero]
    constructor <;> ring

private theorem antiSelfDualCoordinates (R : RingWithHalf) (α : Form2C R) :
    hodgeStarC α = negForm2C α ↔
      IsType11 α ∧ inner2C α (ofReal2 (omegaPrime R)) = cOfReal R.zero := by
  rw [type11Coordinates]
  have hinner : inner2C α (ofReal2 (omegaPrime R)) = cAdd α.c12 α.c34 := by
    simp only [inner2C, ofReal2, omegaPrime, cOfReal, cAdd, cMul,
      rawAdd, rawMul, rawNeg, rawOne, rawZero, mul_zero, mul_one, zero_add, add_zero, neg_zero]
  rw [hinner]
  have htrace : cAdd α.c12 α.c34 = cOfReal R.zero ↔ α.c34 = cNeg α.c12 := by
    rcases α.c12 with ⟨a, b⟩
    rcases α.c34 with ⟨c, d⟩
    simp only [cAdd, cOfReal, cNeg, rawAdd, rawNeg, rawZero, ComplexR.mk.injEq,
      add_comm a c, add_comm b d, add_eq_zero_iff_eq_neg]
  rw [htrace]
  rcases α with ⟨a,b,c,d,e,f⟩
  simp only [hodgeStarC, negForm2C, Form2C.mk.injEq]
  constructor
  · rintro ⟨hf, he, hd, _, _, _⟩
    have he' := congrArg cNeg he
    exact ⟨⟨by simpa only [complexNegNeg] using he', hd⟩, hf⟩
  · rintro ⟨⟨rfl, rfl⟩, rfl⟩
    simp only [complexNegNeg, and_self]

private theorem complexMulI {R : RingWithHalf} (z : ComplexR R) :
    cMul (cI R) z = ⟨R.neg z.im, z.re⟩ := by
  simp [cMul, cI, rawZero, rawOne, rawAdd, rawMul]

private theorem complexMulNegI {R : RingWithHalf} (z : ComplexR R) :
    cMul (cNeg (cI R)) z = ⟨z.im, R.neg z.re⟩ := by
  simp [cMul, cI, cNeg, rawZero, rawOne, rawAdd, rawMul, rawNeg]

private theorem acsSquared {R : RingWithHalf} (u : Vec4 R) :
    acsI (acsI u) = neg4 u := by
  cases u
  rfl

private theorem acsIsometry {R : RingWithHalf} (u v : Vec4 R) :
    inner4 (acsI u) (acsI v) = inner4 u v := by
  simp only [inner4, acsI, rawAdd, rawMul, rawNeg]
  ring

private theorem acsInner {R : RingWithHalf} (u v : Vec4 R) :
    inner4 (acsI u) v = evalForm2 (omegaPrime R) u v := by
  simp only [inner4, acsI, evalForm2, omegaPrime, rawAdd, rawMul, rawNeg, rawZero, rawOne,
    zero_mul, one_mul, add_zero, zero_add]
  ring

private theorem generator20Type (R : RingWithHalf) : IsType20 (gen20 R) := by
  intro u v
  simp only [gen20, evalForm2C, acsI, addForm2C, smulForm2C, ofReal2,
    sdW2, sdW3, cI, cOfReal, cAdd, cMul, ComplexR.mk.injEq,
    rawAdd, rawMul, rawNeg, rawZero, rawOne, zero_mul, mul_zero, one_mul, add_zero,
    zero_add, neg_zero]
  repeat' apply And.intro
  all_goals ring

private theorem generator02Type (R : RingWithHalf) : IsType02 (gen02 R) := by
  intro u v
  simp only [gen02, evalForm2C, acsI, addForm2C, smulForm2C, ofReal2,
    sdW2, sdW3, cI, cNeg, cOfReal, cAdd, cMul, ComplexR.mk.injEq,
    rawAdd, rawMul, rawNeg, rawZero, rawOne, zero_mul, mul_zero, one_mul, add_zero,
    zero_add, neg_zero]
  repeat' apply And.intro
  all_goals ring

private theorem omegaType (R : RingWithHalf) : IsType11 (ofReal2 (omegaPrime R)) := by
  rw [type11Coordinates]
  simp [omegaPrime, ofReal2, cOfReal, cNeg, rawNeg, rawZero]

private theorem selfDualSpan (R : RingWithHalf) (α : Form2C R) :
    hodgeStarC α = α ↔
      ∃ z20 z02 z11 : ComplexR R,
        α = addForm2C (addForm2C (smulForm2C z20 (gen20 R)) (smulForm2C z02 (gen02 R)))
                      (smulForm2C z11 (ofReal2 (omegaPrime R))) := by
  constructor
  · rcases α with ⟨a, b, c, d, e, f⟩
    intro h
    simp only [hodgeStarC, Form2C.mk.injEq] at h
    rcases h with ⟨hf, _, hd, _, he, _⟩
    subst f d e
    refine ⟨⟨R.half * (b.re + c.im), R.half * (b.im - c.re)⟩,
      ⟨R.half * (b.re - c.im), R.half * (b.im + c.re)⟩, a, ?_⟩
    rcases a with ⟨ar, ai⟩
    rcases b with ⟨br, bi⟩
    rcases c with ⟨cr, ci⟩
    simp only [gen20, gen02, omegaPrime, addForm2C, smulForm2C, ofReal2, sdW2, sdW3,
      cI, cOfReal, cNeg, cAdd, cMul, Form2C.mk.injEq, ComplexR.mk.injEq,
      rawAdd, rawMul, rawNeg, rawZero, rawOne, mul_zero, mul_one,
      zero_add, add_zero, neg_zero, true_and, and_true]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · linear_combination -(halfParts br)
    · linear_combination -(halfParts bi)
    · linear_combination -(halfParts cr)
    · linear_combination -(halfParts ci)
    · linear_combination -(halfParts cr)
    · linear_combination -(halfParts ci)
    · linear_combination halfParts br
    · linear_combination halfParts bi
  · rintro ⟨z20, z02, z11, rfl⟩
    simp only [hodgeStarC, gen20, gen02, omegaPrime, addForm2C, smulForm2C, ofReal2,
      sdW2, sdW3, cI, cOfReal, cNeg, cAdd, cMul, Form2C.mk.injEq, ComplexR.mk.injEq,
      rawAdd, rawMul, rawNeg, rawZero, rawOne, mul_zero, mul_one,
      zero_add, add_zero, neg_zero, true_and, and_true]
    repeat' apply And.intro
    all_goals ring

private theorem type21Coordinates {R : RingWithHalf} (η : Form3C R) :
    IsType21 η ↔
      η.c124 = cMul (cI R) η.c123 ∧ η.c234 = cMul (cI R) η.c134 := by
  rcases η with ⟨a, b, c, d⟩
  simp only [IsType21, opJ3, smulForm3C, Form3C.mk.injEq]
  constructor
  · rintro ⟨hb, _, hd, _⟩
    exact ⟨hb, hd⟩
  · rintro ⟨rfl, rfl⟩
    simp [complexMulI, cNeg, rawNeg]

private theorem type12Coordinates {R : RingWithHalf} (η : Form3C R) :
    IsType12 η ↔
      η.c124 = cMul (cNeg (cI R)) η.c123 ∧ η.c234 = cMul (cNeg (cI R)) η.c134 := by
  rcases η with ⟨a, b, c, d⟩
  simp only [IsType12, opJ3, smulForm3C, Form3C.mk.injEq]
  constructor
  · rintro ⟨hb, _, hd, _⟩
    exact ⟨hb, hd⟩
  · rintro ⟨rfl, rfl⟩
    simp only [complexMulNegI]
    simp [cNeg, rawNeg]

private theorem recoverComplexPair {R : RingWithHalf} {a b : R.Carrier} (p m : ComplexR R)
    (ha : a = p.re + m.re) (hai : 0 = p.im + m.im)
    (hb : b = -p.im + m.im) (hbi : 0 = p.re - m.re) :
    p = ⟨R.half * a, -(R.half * b)⟩ ∧ m = ⟨R.half * a, R.half * b⟩ := by
  have hz : 0 = -p.im - m.im := by linear_combination -hai
  obtain ⟨hp, hm⟩ := recoverHalves ha hbi
  obtain ⟨hpi, hmi⟩ := recoverHalves hb hz
  simp only [add_zero, sub_zero] at hp hm hpi hmi
  have hpi' : p.im = -(R.half * b) := by linear_combination -hpi
  change ComplexR.mk p.re p.im = _ ∧ ComplexR.mk m.re m.im = _
  rw [hp, hm, hpi', hmi]
  exact ⟨rfl, rfl⟩

private theorem splitRealThree {R : RingWithHalf} (η : Form3 R) :
    ∃ p m : Form3C R, ofReal3 η = addForm3C p m ∧ IsType21 p ∧ IsType12 m ∧
      m = conjForm3C p ∧
      ∀ p' m' : Form3C R, ofReal3 η = addForm3C p' m' → IsType21 p' →
        IsType12 m' → p' = p ∧ m' = m := by
  rcases η with ⟨a, b, c, d⟩
  let ha := R.half * a
  let hb := R.half * b
  let hc := R.half * c
  let hd := R.half * d
  refine ⟨⟨⟨ha, -hb⟩, ⟨hb, ha⟩, ⟨hc, -hd⟩, ⟨hd, hc⟩⟩,
    ⟨⟨ha, hb⟩, ⟨hb, -ha⟩, ⟨hc, hd⟩, ⟨hd, -hc⟩⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ofReal3, addForm3C, cAdd, cOfReal, rawAdd, rawZero, ha, hb, hc, hd, halfParts]
  · simp [type21Coordinates, complexMulI, rawNeg]
  · simp [type12Coordinates, complexMulNegI, rawNeg]
  · simp [conjForm3C, cConj, rawNeg]
  · rintro ⟨p, p', q, q'⟩ ⟨m, m', n, n'⟩ hs hp hm
    rw [type21Coordinates] at hp
    rw [type12Coordinates] at hm
    obtain ⟨hp', hq'⟩ := hp
    obtain ⟨hm', hn'⟩ := hm
    dsimp only at hp' hq' hm' hn'
    subst p' q' m' n'
    simp only [ofReal3, addForm3C, cAdd, cOfReal, complexMulI, complexMulNegI,
      Form3C.mk.injEq, ComplexR.mk.injEq, rawAdd, rawNeg, rawZero] at hs
    rcases hs with ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩, ⟨hd1, hd2⟩⟩
    obtain ⟨hp, hm⟩ := recoverComplexPair p m ha1 ha2 hb1 hb2
    obtain ⟨hq, hn⟩ := recoverComplexPair q n hc1 hc2 hd1 hd2
    rw [hp, hm, hq, hn]
    simp [complexMulI, complexMulNegI, rawNeg, ha, hb, hc, hd]

private theorem realType21Zero {R : RingWithHalf} (η : Form3 R) :
    IsType21 (ofReal3 η) ↔ η = zeroForm3 R := by
  cases η
  simp [type21Coordinates, ofReal3, cOfReal, zeroForm3, complexMulI,
    rawNeg, rawZero, eq_comm, and_assoc, and_comm]

private theorem wedgeOmega {R : RingWithHalf} (u : Vec4 R) :
    wedge12 u (omegaPrime R) = ⟨u.x3, u.x4, u.x1, u.x2⟩ := by
  simp [wedge12, omegaPrime, rawAdd, rawMul, rawNeg, rawZero, rawOne]

private theorem wedgeOmegaComplex {R : RingWithHalf} (u : Vec4C R) :
    wedge12C u (ofReal2 (omegaPrime R)) = ⟨u.x3, u.x4, u.x1, u.x2⟩ := by
  simp [wedge12C, ofReal2, omegaPrime, cAdd, cMul, cNeg, cOfReal,
    rawAdd, rawMul, rawNeg, rawOne, rawZero]

private theorem wedgeOmegaInverse (R : RingWithHalf) :
    ∃ invL : Form3 R → Vec4 R,
      (∀ α : Vec4 R, invL (wedge12 α (omegaPrime R)) = α) ∧
      (∀ η : Form3 R, wedge12 (invL η) (omegaPrime R) = η) := by
  refine ⟨fun η => ⟨η.c134, η.c234, η.c123, η.c124⟩, ?_, ?_⟩
  · intro α
    rw [wedgeOmega]
  · intro η
    rw [wedgeOmega]

private theorem wedgeSplits {R : RingWithHalf} (α : Vec4 R) :
    let w21 := wedge12C (form1Part10 α) (ofReal2 (omegaPrime R))
    let w12 := wedge12C (form1Part01 α) (ofReal2 (omegaPrime R))
    ofReal3 (wedge12 α (omegaPrime R)) = addForm3C w21 w12 ∧
      IsType21 w21 ∧ IsType12 w12 ∧ w12 = conjForm3C w21 := by
  dsimp only
  simp [wedgeOmega, wedgeOmegaComplex, form1Part10, form1Part01, ofReal3,
    addForm3C, cAdd, cOfReal, type21Coordinates, type12Coordinates, complexMulI,
    complexMulNegI, conjForm3C, cConj, rawAdd, rawMul, rawNeg, rawZero, halfParts]

private theorem altCoordinates {R : RingWithHalf} (p q : Vec4 R) :
    altTangential p q =
      ⟨-p.x2 + q.x1, -p.x1 - q.x2, p.x4 - q.x3, p.x3 + q.x4⟩ := by
  simp [altTangential, addForm3, wedge12, sdW2, sdW3, sub_eq_add_neg,
    rawAdd, rawMul, rawNeg, rawZero, rawOne]

private theorem splitTangential {R : RingWithHalf} (p q : Vec4 R) :
    ∃ n e : Vec4 R, p = add4 n e ∧ q = add4 (neg4 (acsI n)) (acsI e) ∧
      R.add (inner4 n e) (inner4 (neg4 (acsI n)) (acsI e)) = R.zero ∧
      altTangential n (neg4 (acsI n)) = zeroForm3 R ∧
      altTangential p q = altTangential e (acsI e) ∧
      ∀ r : Vec4 R, altSelfDual r p q =
        addForm3 (wedge12 r (omegaPrime R)) (altTangential e (acsI e)) := by
  let n : Vec4 R := ⟨R.half * (p.x1 + -q.x2), R.half * (p.x2 + q.x1),
    R.half * (p.x3 + -q.x4), R.half * (p.x4 + q.x3)⟩
  let e : Vec4 R := ⟨R.half * (p.x1 - -q.x2), R.half * (p.x2 - q.x1),
    R.half * (p.x3 - -q.x4), R.half * (p.x4 - q.x3)⟩
  have hp : p = add4 n e := by
    change Vec4.mk p.x1 p.x2 p.x3 p.x4 = add4 n e
    simp only [add4, n, e, rawAdd, halfSum]
  have hq : q = add4 (neg4 (acsI n)) (acsI e) := by
    change Vec4.mk q.x1 q.x2 q.x3 q.x4 = add4 (neg4 (acsI n)) (acsI e)
    simp only [add4, neg4, acsI, n, e, Vec4.mk.injEq, rawAdd, rawNeg, neg_neg]
    refine ⟨(halfDiff p.x2 q.x1).symm, ?_, (halfDiff p.x4 q.x3).symm, ?_⟩
    · linear_combination halfDiff p.x1 (-q.x2)
    · linear_combination halfDiff p.x3 (-q.x4)
  have hAlt : altTangential p q = altTangential e (acsI e) := by
    rw [hp, hq]
    simp only [altCoordinates, add4, neg4, acsI, rawAdd, rawNeg, Form3.mk.injEq]
    repeat' apply And.intro
    all_goals ring
  refine ⟨n, e, hp, hq, ?_, ?_, hAlt, ?_⟩
  · simp only [inner4, acsI, neg4, rawAdd, rawMul, rawNeg, rawZero]
    ring
  · simp [altCoordinates, neg4, acsI, zeroForm3, rawNeg, rawZero]
  · intro r
    rw [altSelfDual, hAlt]

private theorem altExtensionInverse (R : RingWithHalf) :
    ∃ invExt : Form3 R → Vec4 R,
      (∀ p : Vec4 R, invExt (altTangential p (acsI p)) = p) ∧
      (∀ η : Form3 R, altTangential (invExt η) (acsI (invExt η)) = η) := by
  let invExt : Form3 R → Vec4 R := fun η =>
    ⟨-(R.half * η.c124), -(R.half * η.c123), R.half * η.c234, R.half * η.c134⟩
  refine ⟨invExt, ?_, ?_⟩
  · intro p
    change invExt (altTangential p (acsI p)) = Vec4.mk p.x1 p.x2 p.x3 p.x4
    simp only [altCoordinates, acsI, invExt, Vec4.mk.injEq, rawNeg]
    exact ⟨by linear_combination halfParts p.x1, by linear_combination halfParts p.x2,
      by linear_combination halfParts p.x3, by linear_combination halfParts p.x4⟩
  · intro η
    change altTangential (invExt η) (acsI (invExt η)) = Form3.mk η.c123 η.c124 η.c134 η.c234
    simp [altCoordinates, acsI, invExt, rawNeg, sub_eq_add_neg, halfParts]

theorem OMA.solution : type_of% @OMA.S_mo_275100.main := by
  intro R
  exact ⟨⟨starSquared, starSymmetric, splitRealForm⟩,
    ⟨acsSquared, acsIsometry, acsInner, generator20Type R, generator02Type R, omegaType R,
      selfDualSpan R, antiSelfDualCoordinates R⟩,
    ⟨splitRealThree, realType21Zero, wedgeOmegaInverse R, wedgeSplits⟩,
    ⟨splitTangential, altExtensionInverse R⟩⟩
