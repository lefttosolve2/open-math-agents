import OMAStatements.S_mo_275100

namespace OMA.P_mo_275100

open OMA.S_mo_275100

/-! ## Private Ring Algebra Lemmas -/

section RingLemmas

variable (R : RingWithHalf)

private theorem r_add_zero (x : R.Carrier) : R.add x R.zero = x := by
  rw [R.add_comm, R.zero_add]

private theorem r_add_right_neg (x : R.Carrier) : R.add x (R.neg x) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem r_add_left_cancel {a b c : R.Carrier} (h : R.add a b = R.add a c) : b = c := by
  have h1 : R.add (R.neg a) (R.add a b) = R.add (R.neg a) (R.add a c) := by rw [h]
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

private theorem r_neg_eq_of_add_eq_zero {a b : R.Carrier} (h : R.add a b = R.zero) :
    R.neg a = b := by
  apply r_add_left_cancel R (a := a)
  rw [r_add_right_neg, h]

private theorem r_neg_zero : R.neg R.zero = R.zero :=
  r_neg_eq_of_add_eq_zero R (R.zero_add R.zero)

private theorem r_neg_neg (x : R.Carrier) : R.neg (R.neg x) = x :=
  r_neg_eq_of_add_eq_zero R (R.add_left_neg x)

private theorem r_neg_add (x y : R.Carrier) :
    R.neg (R.add x y) = R.add (R.neg x) (R.neg y) := by
  apply r_neg_eq_of_add_eq_zero R
  rw [R.add_assoc, ← R.add_assoc y (R.neg x) (R.neg y), R.add_comm y (R.neg x),
      R.add_assoc (R.neg x) y (R.neg y), r_add_right_neg, r_add_zero, r_add_right_neg]

private theorem r_add_add_add_comm (a b c d : R.Carrier) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, R.add_assoc, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d]

private theorem r_swap_ac (a b c d : R.Carrier) :
    R.add (R.add a b) (R.add c d) = R.add (R.add c b) (R.add a d) := by
  rw [r_add_add_add_comm, R.add_comm a c, r_add_add_add_comm]

private theorem r_swap_bd (a b c d : R.Carrier) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a d) (R.add c b) := by
  rw [r_add_add_add_comm, R.add_comm b d, r_add_add_add_comm]

private theorem r_mul_one (x : R.Carrier) : R.mul x R.one = x := by
  rw [R.mul_comm, R.one_mul]

private theorem r_right_distrib (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem r_mul_zero (x : R.Carrier) : R.mul x R.zero = R.zero := by
  have h : R.add (R.mul x R.zero) (R.mul x R.zero) = R.add (R.mul x R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, r_add_zero]
  exact r_add_left_cancel R h

private theorem r_zero_mul (x : R.Carrier) : R.mul R.zero x = R.zero := by
  rw [R.mul_comm, r_mul_zero]

private theorem r_mul_neg (x y : R.Carrier) : R.mul x (R.neg y) = R.neg (R.mul x y) := by
  symm
  apply r_neg_eq_of_add_eq_zero R
  rw [← R.left_distrib, r_add_right_neg, r_mul_zero]

private theorem r_neg_mul (x y : R.Carrier) : R.mul (R.neg x) y = R.neg (R.mul x y) := by
  rw [R.mul_comm, r_mul_neg, R.mul_comm]

private theorem r_neg_mul_neg (x y : R.Carrier) : R.mul (R.neg x) (R.neg y) = R.mul x y := by
  rw [r_neg_mul, r_mul_neg, r_neg_neg]

private theorem r_half_mul_two_x (x : R.Carrier) :
    R.mul R.half (R.add x x) = x := by
  have h : R.add x x = R.mul (R.add R.one R.one) x := by
    rw [r_right_distrib, R.one_mul]
  rw [h, ← R.mul_assoc, R.mul_comm R.half (R.add R.one R.one), R.two_mul_half, R.one_mul]

private theorem r_half_add_half (x : R.Carrier) :
    R.add (R.mul R.half x) (R.mul R.half x) = x := by
  rw [← R.left_distrib, r_half_mul_two_x]

private theorem r_two_eq_cancel {x y : R.Carrier} (h : R.add x x = R.add y y) : x = y := by
  have h1 : R.mul R.half (R.add x x) = R.mul R.half (R.add y y) := by rw [h]
  rw [r_half_mul_two_x, r_half_mul_two_x] at h1
  exact h1

private theorem r_eq_zero_of_neg_eq {x : R.Carrier} (h : R.neg x = x) : x = R.zero := by
  apply r_two_eq_cancel R
  rw [r_add_zero]
  conv => lhs; lhs; rw [← h]
  exact R.add_left_neg x

private theorem r_half_sum_diff (a b : R.Carrier) :
    R.add (R.mul R.half (R.add a b)) (R.mul R.half (R.add a (R.neg b))) = a := by
  rw [← R.left_distrib, r_add_add_add_comm, r_add_right_neg, r_add_zero, r_half_mul_two_x]

private theorem r_half_diff_sum (a b : R.Carrier) :
    R.add (R.mul R.half (R.add a b)) (R.neg (R.mul R.half (R.add a (R.neg b)))) = b := by
  rw [← r_mul_neg, ← R.left_distrib, r_neg_add, r_neg_neg,
      r_add_add_add_comm, r_add_right_neg, R.zero_add, r_half_mul_two_x]

private theorem r_half_sum_neg_diff (a b : R.Carrier) :
    R.add (R.mul R.half (R.add a (R.neg b))) (R.mul R.half (R.add a b)) = a := by
  rw [R.add_comm, r_half_sum_diff]

private theorem r_half_neg_add_half (a b : R.Carrier) :
    R.add (R.neg (R.mul R.half (R.add a (R.neg b)))) (R.mul R.half (R.add a b)) = b := by
  rw [R.add_comm, r_half_diff_sum]

/-! ## ComplexR Helper Lemmas -/

private theorem cAdd_comm (z w : ComplexR R) : cAdd z w = cAdd w z := by
  cases z; cases w; simp only [cAdd, R.add_comm]

private theorem cAdd_assoc (a b c : ComplexR R) : cAdd (cAdd a b) c = cAdd a (cAdd b c) := by
  cases a; cases b; cases c; simp only [cAdd, R.add_assoc]

private theorem cAdd_zero (z : ComplexR R) : cAdd z (cOfReal R.zero) = z := by
  cases z; simp only [cAdd, cOfReal, r_add_zero]

private theorem cZero_add (z : ComplexR R) : cAdd (cOfReal R.zero) z = z := by
  cases z; simp only [cAdd, cOfReal, R.zero_add]

private theorem cAdd_right_neg (z : ComplexR R) : cAdd z (cNeg z) = cOfReal R.zero := by
  cases z; simp only [cAdd, cNeg, cOfReal, r_add_right_neg]

private theorem cNeg_neg (z : ComplexR R) : cNeg (cNeg z) = z := by
  cases z; simp only [cNeg, r_neg_neg]

private theorem cNeg_zero : cNeg (cOfReal R.zero) = cOfReal R.zero := by
  simp only [cNeg, cOfReal, r_neg_zero]

private theorem cNeg_add (z w : ComplexR R) : cNeg (cAdd z w) = cAdd (cNeg z) (cNeg w) := by
  cases z; cases w; simp only [cNeg, cAdd, r_neg_add]

private theorem cMul_zero (z : ComplexR R) : cMul z (cOfReal R.zero) = cOfReal R.zero := by
  cases z; simp only [cMul, cOfReal, r_mul_zero, r_neg_zero, r_add_zero]

private theorem cZero_mul (z : ComplexR R) : cMul (cOfReal R.zero) z = cOfReal R.zero := by
  cases z; simp only [cMul, cOfReal, r_zero_mul, r_neg_zero, r_add_zero]

private theorem cMul_one (z : ComplexR R) : cMul z (cOfReal R.one) = z := by
  cases z
  simp only [cMul, cOfReal, r_mul_one, r_mul_zero, r_neg_zero, r_add_zero, R.zero_add]

private theorem cOne_mul (z : ComplexR R) : cMul (cOfReal R.one) z = z := by
  cases z
  simp only [cMul, cOfReal, R.one_mul, r_zero_mul, r_neg_zero, r_add_zero]

private theorem cMul_neg (z w : ComplexR R) : cMul z (cNeg w) = cNeg (cMul z w) := by
  cases z; cases w
  simp only [cMul, cNeg, r_mul_neg, r_neg_add]

private theorem cNeg_mul (z w : ComplexR R) : cMul (cNeg z) w = cNeg (cMul z w) := by
  cases z; cases w
  simp only [cMul, cNeg, r_neg_mul, r_neg_add]

private theorem cMul_cI (z : ComplexR R) : cMul (cI R) z = ⟨R.neg z.im, z.re⟩ := by
  cases z
  simp only [cMul, cI, r_zero_mul, R.one_mul, R.zero_add]

private theorem cMul_neg_cI (z : ComplexR R) : cMul (cNeg (cI R)) z = ⟨z.im, R.neg z.re⟩ := by
  rw [cNeg_mul, cMul_cI]
  cases z
  simp only [cNeg, r_neg_neg]

private theorem cMul_ofReal (z : ComplexR R) (a : R.Carrier) :
    cMul z (cOfReal a) = ⟨R.mul z.re a, R.mul z.im a⟩ := by
  cases z
  simp only [cMul, cOfReal, r_mul_zero, r_neg_zero, r_add_zero, R.zero_add]

private theorem cOfReal_mul (a b : R.Carrier) :
    cMul (cOfReal a) (cOfReal b) = cOfReal (R.mul a b) := by
  simp only [cMul, cOfReal, r_zero_mul, r_mul_zero, r_neg_zero, r_add_zero]

private theorem cOfReal_add (a b : R.Carrier) :
    cAdd (cOfReal a) (cOfReal b) = cOfReal (R.add a b) := by
  simp only [cAdd, cOfReal, r_add_zero]

private theorem cAdd_left_cancel {a b c : ComplexR R} (h : cAdd a b = cAdd a c) : b = c := by
  cases a; cases b; cases c
  simp only [cAdd, ComplexR.mk.injEq] at h ⊢
  exact ⟨r_add_left_cancel R h.1, r_add_left_cancel R h.2⟩

private theorem cTwo_eq_cancel {z w : ComplexR R} (h : cAdd z z = cAdd w w) : z = w := by
  cases z; cases w
  simp only [cAdd, ComplexR.mk.injEq] at h ⊢
  exact ⟨r_two_eq_cancel R h.1, r_two_eq_cancel R h.2⟩

private theorem cAdd_add_add_comm (a b c d : ComplexR R) :
    cAdd (cAdd a b) (cAdd c d) = cAdd (cAdd a c) (cAdd b d) := by
  cases a; cases b; cases c; cases d
  simp only [cAdd, r_add_add_add_comm]

private theorem cAdd6_rearr (a b1 b2 c d f : ComplexR R) :
    cAdd (cAdd (cAdd a b2) (cAdd d c)) (cAdd b1 f) =
    cAdd (cAdd (cAdd a b1) (cAdd c d)) (cAdd b2 f) := by
  rw [cAdd_comm R d c,
      cAdd_assoc R (cAdd a b2) (cAdd c d) (cAdd b1 f),
      cAdd_comm R (cAdd c d) (cAdd b1 f),
      ← cAdd_assoc R (cAdd a b2) (cAdd b1 f) (cAdd c d),
      cAdd_add_add_comm R a b2 b1 f,
      cAdd_assoc R (cAdd a b1) (cAdd b2 f) (cAdd c d),
      cAdd_comm R (cAdd b2 f) (cAdd c d),
      ← cAdd_assoc R (cAdd a b1) (cAdd c d) (cAdd b2 f)]

/-! ## Part 1: 4D Hodge Star & Orthogonal Splitting -/

private theorem hodgeStar_invol (ω : Form2 R) : hodgeStar (hodgeStar ω) = ω := by
  cases ω
  simp only [hodgeStar, r_neg_neg]

private theorem hodgeStar_add (α β : Form2 R) :
    hodgeStar (addForm2 α β) = addForm2 (hodgeStar α) (hodgeStar β) := by
  cases α; cases β
  simp only [hodgeStar, addForm2, r_neg_add]

private theorem inner2_neg_right (α β : Form2 R) :
    inner2 α (negForm2 β) = R.neg (inner2 α β) := by
  cases α; cases β
  simp only [inner2, negForm2, r_mul_neg, r_neg_add]

private theorem inner2_hodgeStar_symm (α β : Form2 R) :
    inner2 (hodgeStar α) β = inner2 α (hodgeStar β) := by
  cases α with | mk a12 a13 a14 a23 a24 a34 =>
  cases β with | mk b12 b13 b14 b23 b24 b34 =>
  simp only [inner2, hodgeStar, r_neg_mul, r_mul_neg]
  rw [R.add_comm (R.mul a23 b14) (R.mul a14 b23)]
  rw [R.add_comm (R.neg (R.mul a13 b24)) (R.mul a12 b34)]
  rw [R.add_comm (R.add (R.mul a34 b12) (R.neg (R.mul a24 b13)))
                 (R.add (R.mul a14 b23) (R.mul a23 b14))]
  rw [R.add_assoc (R.add (R.mul a14 b23) (R.mul a23 b14))]
  rw [R.add_comm (R.add (R.mul a34 b12) (R.neg (R.mul a24 b13)))
                 (R.add (R.mul a12 b34) (R.neg (R.mul a13 b24)))]
  rw [← R.add_assoc (R.add (R.mul a14 b23) (R.mul a23 b14))]
  rw [R.add_comm (R.add (R.mul a14 b23) (R.mul a23 b14))
                 (R.add (R.mul a12 b34) (R.neg (R.mul a13 b24)))]
  rw [R.add_comm (R.mul a34 b12) (R.neg (R.mul a24 b13))]

private theorem inner2_sd_asd_zero {α β : Form2 R}
    (hα : hodgeStar α = α) (hβ : hodgeStar β = negForm2 β) :
    inner2 α β = R.zero := by
  apply r_eq_zero_of_neg_eq R
  rw [← inner2_neg_right, ← hβ, ← inner2_hodgeStar_symm, hα]

private theorem form2_sd_asd_decomp (ω : Form2 R) :
    ∃ ωp ωm : Form2 R,
      ω = addForm2 ωp ωm ∧
      hodgeStar ωp = ωp ∧
      hodgeStar ωm = negForm2 ωm ∧
      inner2 ωp ωm = R.zero ∧
      ∀ ωp' ωm' : Form2 R,
        ω = addForm2 ωp' ωm' → hodgeStar ωp' = ωp' → hodgeStar ωm' = negForm2 ωm' →
        ωp' = ωp ∧ ωm' = ωm := by
  let h := R.half
  let ωp : Form2 R :=
    ⟨R.mul h (R.add ω.c12 ω.c34),
     R.mul h (R.add ω.c13 (R.neg ω.c24)),
     R.mul h (R.add ω.c14 ω.c23),
     R.mul h (R.add ω.c23 ω.c14),
     R.mul h (R.add ω.c24 (R.neg ω.c13)),
     R.mul h (R.add ω.c34 ω.c12)⟩
  let ωm : Form2 R :=
    ⟨R.mul h (R.add ω.c12 (R.neg ω.c34)),
     R.mul h (R.add ω.c13 ω.c24),
     R.mul h (R.add ω.c14 (R.neg ω.c23)),
     R.mul h (R.add ω.c23 (R.neg ω.c14)),
     R.mul h (R.add ω.c24 ω.c13),
     R.mul h (R.add ω.c34 (R.neg ω.c12))⟩
  have hsum : ω = addForm2 ωp ωm := by
    cases ω
    simp only [ωp, ωm, h, addForm2, Form2.mk.injEq]
    exact ⟨(r_half_sum_diff R _ _).symm, (r_half_sum_neg_diff R _ _).symm,
           (r_half_sum_diff R _ _).symm, (r_half_sum_diff R _ _).symm,
           (r_half_sum_neg_diff R _ _).symm, (r_half_sum_diff R _ _).symm⟩
  have hsd : hodgeStar ωp = ωp := by
    simp only [ωp, hodgeStar, Form2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [R.add_comm]
    · rw [← r_mul_neg, r_neg_add, r_neg_neg, R.add_comm]
    · rw [R.add_comm]
    · rw [R.add_comm]
    · rw [← r_mul_neg, r_neg_add, r_neg_neg, R.add_comm]
    · rw [R.add_comm]
  have hasd : hodgeStar ωm = negForm2 ωm := by
    simp only [ωm, hodgeStar, negForm2, Form2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← r_mul_neg, r_neg_add, r_neg_neg, R.add_comm]
    · rw [R.add_comm]
    · rw [← r_mul_neg, r_neg_add, r_neg_neg, R.add_comm]
    · rw [← r_mul_neg, r_neg_add, r_neg_neg, R.add_comm]
    · rw [R.add_comm]
    · rw [← r_mul_neg, r_neg_add, r_neg_neg, R.add_comm]
  have horth : inner2 ωp ωm = R.zero := inner2_sd_asd_zero R hsd hasd
  refine ⟨ωp, ωm, hsum, hsd, hasd, horth, ?_⟩
  intro ωp' ωm' hsum' hsd' hasd'
  have hstar_eq : addForm2 ωp' (negForm2 ωm') = addForm2 ωp (negForm2 ωm) := by
    have h1 : hodgeStar ω = addForm2 ωp' (negForm2 ωm') := by
      rw [hsum', hodgeStar_add, hsd', hasd']
    have h2 : hodgeStar ω = addForm2 ωp (negForm2 ωm) := by
      rw [hsum, hodgeStar_add, hsd, hasd]
    rw [← h1, h2]
  have hsum_eq : addForm2 ωp' ωm' = addForm2 ωp ωm := by
    rw [← hsum', hsum]
  have hp_eq : ωp' = ωp := by
    have h2p : addForm2 ωp' ωp' = addForm2 ωp ωp := by
      have cancel : ∀ a b : Form2 R,
          addForm2 (addForm2 a b) (addForm2 a (negForm2 b)) = addForm2 a a := by
        intro a b
        cases a; cases b
        simp only [addForm2, negForm2, Form2.mk.injEq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          (rw [r_add_add_add_comm, r_add_right_neg, r_add_zero])
      rw [← cancel ωp' ωm', hsum_eq, hstar_eq, cancel ωp ωm]
    cases ωp'
    simp only [addForm2, Form2.mk.injEq] at h2p
    simp only [ωp, Form2.mk.injEq]
    exact ⟨r_two_eq_cancel R h2p.1, r_two_eq_cancel R h2p.2.1, r_two_eq_cancel R h2p.2.2.1,
           r_two_eq_cancel R h2p.2.2.2.1, r_two_eq_cancel R h2p.2.2.2.2.1,
           r_two_eq_cancel R h2p.2.2.2.2.2⟩
  have hm_eq : ωm' = ωm := by
    rw [hp_eq] at hsum_eq
    cases ωm'
    simp only [addForm2, Form2.mk.injEq] at hsum_eq
    simp only [ωm, Form2.mk.injEq]
    exact ⟨r_add_left_cancel R hsum_eq.1, r_add_left_cancel R hsum_eq.2.1,
           r_add_left_cancel R hsum_eq.2.2.1, r_add_left_cancel R hsum_eq.2.2.2.1,
           r_add_left_cancel R hsum_eq.2.2.2.2.1, r_add_left_cancel R hsum_eq.2.2.2.2.2⟩
  exact ⟨hp_eq, hm_eq⟩

/-! ## Part 2: Almost-Complex Structure `I` & Complexified Type Decomposition -/

private theorem acsI_sq (u : Vec4 R) : acsI (acsI u) = neg4 u := by
  cases u; simp only [acsI, neg4]

private theorem inner4_acsI (u v : Vec4 R) : inner4 (acsI u) (acsI v) = inner4 u v := by
  cases u; cases v
  simp only [inner4, acsI, r_neg_mul_neg]
  rw [R.add_comm (R.mul _ _) (R.mul _ _)]
  conv => lhs; rhs; rw [R.add_comm]

private theorem inner4_acsI_eq_omegaPrime (u v : Vec4 R) :
    inner4 (acsI u) v = evalForm2 (omegaPrime R) u v := by
  cases u; cases v
  simp only [inner4, acsI, evalForm2, omegaPrime,
    R.one_mul, r_zero_mul, r_add_zero, R.zero_add, r_neg_mul]
  rw [R.add_comm (R.neg (R.mul _ _)) (R.mul _ _)]
  conv => lhs; rhs; rw [R.add_comm]

private theorem evalForm2C_ofReal2 (α : Form2 R) (u v : Vec4 R) :
    evalForm2C (ofReal2 α) u v = cOfReal (evalForm2 α u v) := by
  cases α; cases u; cases v
  simp only [evalForm2C, ofReal2, evalForm2, cOfReal_mul, cOfReal_add]

private theorem isType11_omegaPrime : IsType11 (ofReal2 (omegaPrime R)) := by
  intro u v
  rw [evalForm2C_ofReal2, evalForm2C_ofReal2]
  congr 1
  rw [← inner4_acsI_eq_omegaPrime, ← inner4_acsI_eq_omegaPrime, acsI_sq]
  cases u; cases v
  simp only [inner4, neg4, acsI, r_neg_mul, r_mul_neg, r_neg_neg]
  rw [R.add_comm (R.neg (R.mul _ _)) (R.mul _ _)]
  conv => lhs; rhs; rw [R.add_comm]

private theorem gen20_eq :
    gen20 R = ⟨cOfReal R.zero, cOfReal R.one, cI R, cI R, cOfReal (R.neg R.one), cOfReal R.zero⟩ := by
  simp only [gen20, addForm2C, ofReal2, smulForm2C, sdW2, sdW3,
    cMul_zero, cMul_one, cAdd_zero, cZero_add]

private theorem gen02_eq :
    gen02 R = ⟨cOfReal R.zero, cOfReal R.one, cNeg (cI R), cNeg (cI R),
               cOfReal (R.neg R.one), cOfReal R.zero⟩ := by
  simp only [gen02, addForm2C, ofReal2, smulForm2C, sdW2, sdW3,
    cMul_zero, cMul_one, cAdd_zero, cZero_add]

private theorem evalForm2C_gen20 (u v : Vec4 R) :
    let d13 := R.add (R.mul u.x1 v.x3) (R.neg (R.mul u.x3 v.x1))
    let d14 := R.add (R.mul u.x1 v.x4) (R.neg (R.mul u.x4 v.x1))
    let d23 := R.add (R.mul u.x2 v.x3) (R.neg (R.mul u.x3 v.x2))
    let d24 := R.add (R.mul u.x2 v.x4) (R.neg (R.mul u.x4 v.x2))
    evalForm2C (gen20 R) u v = ⟨R.add d13 (R.neg d24), R.add d14 d23⟩ := by
  rw [gen20_eq]
  simp only [evalForm2C, cMul_ofReal]
  simp only [cOfReal, cI, cAdd, r_zero_mul, R.one_mul, r_neg_mul, R.zero_add, r_add_zero]

private theorem evalForm2C_gen02 (u v : Vec4 R) :
    let d13 := R.add (R.mul u.x1 v.x3) (R.neg (R.mul u.x3 v.x1))
    let d14 := R.add (R.mul u.x1 v.x4) (R.neg (R.mul u.x4 v.x1))
    let d23 := R.add (R.mul u.x2 v.x3) (R.neg (R.mul u.x3 v.x2))
    let d24 := R.add (R.mul u.x2 v.x4) (R.neg (R.mul u.x4 v.x2))
    evalForm2C (gen02 R) u v = ⟨R.add d13 (R.neg d24), R.neg (R.add d14 d23)⟩ := by
  rw [gen02_eq]
  simp only [evalForm2C, cMul_ofReal]
  simp only [cOfReal, cI, cNeg, cAdd, r_zero_mul, R.one_mul, r_neg_mul, r_neg_zero,
    R.zero_add, r_add_zero, r_neg_add]

private theorem isType20_gen20 : IsType20 (gen20 R) := by
  intro u v
  constructor
  · rw [evalForm2C_gen20, evalForm2C_gen20, cMul_cI]
    cases u; cases v
    simp only [acsI, ComplexR.mk.injEq, r_neg_mul, r_neg_neg, r_neg_add]
    exact ⟨r_swap_ac R _ _ _ _, r_swap_ac R _ _ _ _⟩
  · rw [evalForm2C_gen20, evalForm2C_gen20, cMul_cI]
    cases u; cases v
    simp only [acsI, ComplexR.mk.injEq, r_mul_neg, r_neg_neg, r_neg_add]
    exact ⟨r_swap_bd R _ _ _ _, r_swap_bd R _ _ _ _⟩

private theorem isType02_gen02 : IsType02 (gen02 R) := by
  intro u v
  constructor
  · rw [evalForm2C_gen02, evalForm2C_gen02, cMul_neg_cI]
    cases u; cases v
    simp only [acsI, ComplexR.mk.injEq, r_neg_mul, r_neg_neg, r_neg_add]
    exact ⟨r_swap_ac R _ _ _ _, r_swap_ac R _ _ _ _⟩
  · rw [evalForm2C_gen02, evalForm2C_gen02, cMul_neg_cI]
    cases u; cases v
    simp only [acsI, ComplexR.mk.injEq, r_mul_neg, r_neg_neg, r_neg_add]
    exact ⟨r_swap_bd R _ _ _ _, r_swap_bd R _ _ _ _⟩

private theorem hodgeStarC_sd_iff (α : Form2C R) :
    hodgeStarC α = α ↔
      ∃ z20 z02 z11 : ComplexR R,
        α = addForm2C (addForm2C (smulForm2C z20 (gen20 R)) (smulForm2C z02 (gen02 R)))
                      (smulForm2C z11 (ofReal2 (omegaPrime R))) := by
  constructor
  · intro hα
    cases α with | mk a12 a13 a14 a23 a24 a34 =>
    simp only [hodgeStarC, Form2C.mk.injEq] at hα
    rcases hα with ⟨h34, h24, h23, h14, h13, h12⟩
    let h := R.half
    let z20 : ComplexR R := ⟨R.mul h (R.add a13.re a14.im), R.mul h (R.add a13.im (R.neg a14.re))⟩
    let z02 : ComplexR R := ⟨R.mul h (R.add a13.re (R.neg a14.im)), R.mul h (R.add a13.im a14.re)⟩
    refine ⟨z20, z02, a12, ?_⟩
    rw [gen20_eq, gen02_eq]
    simp only [addForm2C, smulForm2C, ofReal2, omegaPrime,
      cMul_zero, cMul_one, cAdd_zero, cZero_add, Form2C.mk.injEq]
    have hz13 : cAdd z20 z02 = a13 := by
      cases a13; cases a14
      simp only [z20, z02, h, cAdd, ComplexR.mk.injEq]
      exact ⟨r_half_sum_diff R _ _, r_half_sum_neg_diff R _ _⟩
    have hz14 : cAdd (cMul z20 (cI R)) (cMul z02 (cNeg (cI R))) = a14 := by
      cases a13; cases a14
      simp only [z20, z02, h, cAdd, cMul, cI, cNeg,
        r_mul_zero, r_mul_one, r_mul_neg, r_neg_zero,
        R.zero_add, r_add_zero, r_neg_neg, ComplexR.mk.injEq]
      exact ⟨r_half_neg_add_half R _ _, r_half_diff_sum R _ _⟩
    have hz24 : cAdd (cMul z20 (cOfReal (R.neg R.one))) (cMul z02 (cOfReal (R.neg R.one))) =
        cNeg a13 := by
      have hneg1 : ∀ z : ComplexR R, cMul z (cOfReal (R.neg R.one)) = cNeg z := by
        intro z
        rw [cMul_ofReal]
        cases z
        simp only [cNeg, r_mul_neg, r_mul_one]
      rw [hneg1, hneg1, ← cNeg_add, hz13]
    refine ⟨trivial, hz13.symm, hz14.symm, ?_, ?_, h12.symm⟩
    · rw [h23, hz14]
    · rw [← h13, hz24]
  · rintro ⟨z20, z02, z11, rfl⟩
    rw [gen20_eq, gen02_eq]
    simp only [hodgeStarC, addForm2C, smulForm2C, ofReal2, omegaPrime,
      cMul_zero, cMul_one, cAdd_zero, cZero_add, Form2C.mk.injEq]
    have hneg1 : ∀ z : ComplexR R, cMul z (cOfReal (R.neg R.one)) = cNeg z := by
      intro z
      rw [cMul_ofReal]
      cases z
      simp only [cNeg, r_mul_neg, r_mul_one]
    simp only [hneg1, cNeg_add, cNeg_neg, and_self]

private theorem hodgeStarC_asd_iff (α : Form2C R) :
    hodgeStarC α = negForm2C α ↔
      IsType11 α ∧ inner2C α (ofReal2 (omegaPrime R)) = cOfReal R.zero := by
  constructor
  · intro hα
    cases α with | mk a12 a13 a14 a23 a24 a34 =>
    simp only [hodgeStarC, negForm2C, Form2C.mk.injEq] at hα
    rcases hα with ⟨h34, h24, h23, h14, h13, h12⟩
    have ha24 : a24 = a13 := by
      have := congrArg cNeg h13
      simpa only [cNeg_neg] using this.symm
    constructor
    · intro u v
      cases u with | mk u1 u2 u3 u4 =>
      cases v with | mk v1 v2 v3 v4 =>
      simp only [evalForm2C, acsI, h34, ha24, h23]
      have hd12 : R.add (R.mul (R.neg u2) v1) (R.neg (R.mul u1 (R.neg v2))) =
                  R.add (R.mul u1 v2) (R.neg (R.mul u2 v1)) := by
        rw [r_neg_mul, r_mul_neg, r_neg_neg, R.add_comm]
      have hd34 : R.add (R.mul (R.neg u4) v3) (R.neg (R.mul u3 (R.neg v4))) =
                  R.add (R.mul u3 v4) (R.neg (R.mul u4 v3)) := by
        rw [r_neg_mul, r_mul_neg, r_neg_neg, R.add_comm]
      have hd13 : R.add (R.mul (R.neg u2) (R.neg v4)) (R.neg (R.mul (R.neg u4) (R.neg v2))) =
                  R.add (R.mul u2 v4) (R.neg (R.mul u4 v2)) := by
        rw [r_neg_mul_neg, r_neg_mul_neg]
      have hd14 : R.add (R.mul (R.neg u2) v3) (R.neg (R.mul u3 (R.neg v2))) =
                  R.neg (R.add (R.mul u2 v3) (R.neg (R.mul u3 v2))) := by
        rw [r_neg_mul, r_mul_neg, r_neg_neg, r_neg_add, r_neg_neg]
      have hd23 : R.add (R.mul u1 (R.neg v4)) (R.neg (R.mul (R.neg u4) v1)) =
                  R.neg (R.add (R.mul u1 v4) (R.neg (R.mul u4 v1))) := by
        rw [r_mul_neg, r_neg_mul, r_neg_neg, r_neg_add, r_neg_neg]
      rw [hd12, hd34, hd13, hd14, hd23]
      have hneg_ofReal : ∀ x : R.Carrier, cOfReal (R.neg x) = cNeg (cOfReal x) := by
        intro x; simp only [cOfReal, cNeg, r_neg_zero]
      rw [hneg_ofReal, hneg_ofReal, cMul_neg, cMul_neg, cNeg_mul, cNeg_neg, cNeg_mul R a14]
      exact cAdd6_rearr R _ _ _ _ _ _
    · simp only [inner2C, ofReal2, omegaPrime,
        cMul_zero, cMul_one, cAdd_zero, cZero_add, h34, cAdd_right_neg]
  · rintro ⟨h11, horth⟩
    cases α with | mk a12 a13 a14 a23 a24 a34 =>
    simp only [inner2C, ofReal2, omegaPrime,
      cMul_zero, cMul_one, cAdd_zero, cZero_add] at horth
    have h34 : a34 = cNeg a12 := by
      apply cAdd_left_cancel R (a := a12)
      rw [horth, cAdd_right_neg]
    have h12 : a12 = cNeg a34 := by
      rw [h34, cNeg_neg]
    let e1 : Vec4 R := ⟨R.one, R.zero, R.zero, R.zero⟩
    let e3 : Vec4 R := ⟨R.zero, R.zero, R.one, R.zero⟩
    let e4 : Vec4 R := ⟨R.zero, R.zero, R.zero, R.one⟩
    have h13_eq : a24 = a13 := by
      have h := h11 e1 e3
      simp only [e1, e3, evalForm2C, acsI, r_mul_zero, r_zero_mul, R.one_mul,
        r_neg_zero, R.zero_add, r_add_zero, cMul_zero, cMul_one, cAdd_zero, cZero_add] at h
      exact h
    have h14_eq : cNeg a23 = a14 := by
      have h := h11 e1 e4
      simp only [e1, e4, evalForm2C, acsI, r_mul_zero, r_zero_mul, R.one_mul,
        r_mul_neg, r_neg_zero, R.zero_add, r_add_zero, cMul_zero, cMul_one,
        cAdd_zero, cZero_add] at h
      have hneg1 : cMul a23 (cOfReal (R.neg R.one)) = cNeg a23 := by
        rw [cMul_ofReal]
        cases a23
        simp only [cNeg, r_mul_neg, r_mul_one]
      rw [hneg1] at h
      exact h
    have h23 : a23 = cNeg a14 := by
      rw [← h14_eq, cNeg_neg]
    simp only [hodgeStarC, negForm2C, Form2C.mk.injEq]
    exact ⟨h34, by rw [h13_eq], h23, h14_eq.symm, by rw [h13_eq], h12⟩

/-! ## Part 3: Real 3-Forms, Conjugate Symmetry & Lefschetz Bijection -/

private theorem opJ3_add (η θ : Form3C R) : opJ3 (addForm3C η θ) = addForm3C (opJ3 η) (opJ3 θ) := by
  cases η; cases θ; simp only [opJ3, addForm3C, cNeg_add]

private theorem form3_decomp_real (η : Form3 R) :
    ∃ η21 η12 : Form3C R,
      ofReal3 η = addForm3C η21 η12 ∧
      IsType21 η21 ∧
      IsType12 η12 ∧
      η12 = conjForm3C η21 ∧
      ∀ η21' η12' : Form3C R,
        ofReal3 η = addForm3C η21' η12' → IsType21 η21' → IsType12 η12' →
        η21' = η21 ∧ η12' = η12 := by
  let h := R.half
  let η21 : Form3C R :=
    ⟨⟨R.mul h η.c123, R.mul h (R.neg η.c124)⟩,
     ⟨R.mul h η.c124, R.mul h η.c123⟩,
     ⟨R.mul h η.c134, R.mul h (R.neg η.c234)⟩,
     ⟨R.mul h η.c234, R.mul h η.c134⟩⟩
  let η12 : Form3C R := conjForm3C η21
  have hsum : ofReal3 η = addForm3C η21 η12 := by
    cases η
    simp only [ofReal3, addForm3C, η21, η12, conjForm3C, cOfReal, cAdd, cConj, h,
      r_half_add_half, r_add_right_neg]
  have h21 : IsType21 η21 := by
    simp only [IsType21, opJ3, smulForm3C, η21, h, cMul_cI, cNeg, r_mul_neg, r_neg_neg]
  have h12 : IsType12 η12 := by
    simp only [IsType12, opJ3, smulForm3C, η12, conjForm3C, η21, h, cConj, cMul_neg_cI]
    simp only [cNeg, r_mul_neg, r_neg_neg]
  refine ⟨η21, η12, hsum, h21, h12, rfl, ?_⟩
  intro η21' η12' hsum' h21' h12'
  have hJ : opJ3 (ofReal3 η) =
      addForm3C (smulForm3C (cI R) η21') (smulForm3C (cNeg (cI R)) η12') := by
    rw [hsum', opJ3_add, h21', h12']
  have hJ0 : opJ3 (ofReal3 η) =
      addForm3C (smulForm3C (cI R) η21) (smulForm3C (cNeg (cI R)) η12) := by
    rw [hsum, opJ3_add, h21, h12]
  have hsum_eq : addForm3C η21' η12' = addForm3C η21 η12 := by
    rw [← hsum', hsum]
  have hJ_eq : addForm3C (smulForm3C (cI R) η21') (smulForm3C (cNeg (cI R)) η12') =
               addForm3C (smulForm3C (cI R) η21) (smulForm3C (cNeg (cI R)) η12) := by
    rw [← hJ, hJ0]
  have hcomp : ∀ a b a' b' : ComplexR R,
      cAdd a' b' = cAdd a b →
      cAdd (cMul (cI R) a') (cMul (cNeg (cI R)) b') =
        cAdd (cMul (cI R) a) (cMul (cNeg (cI R)) b) →
      a' = a ∧ b' = b := by
    intro a b a' b' hs hj
    have hmul : ∀ z w : ComplexR R,
        cMul (cNeg (cI R)) (cAdd (cMul (cI R) z) (cMul (cNeg (cI R)) w)) = cAdd z (cNeg w) := by
      intro z w
      rw [cMul_cI, cMul_neg_cI]
      cases z; cases w
      simp only [cAdd, cMul_neg_cI]
      simp only [cNeg, r_neg_add, r_neg_neg]
    have hdiff : cAdd a' (cNeg b') = cAdd a (cNeg b) := by
      have := congrArg (cMul (cNeg (cI R))) hj
      rwa [hmul, hmul] at this
    have h2a : cAdd a' a' = cAdd a a := by
      have cancel : ∀ x y : ComplexR R, cAdd (cAdd x y) (cAdd x (cNeg y)) = cAdd x x := by
        intro x y
        rw [cAdd_add_add_comm, cAdd_right_neg, cAdd_zero]
      rw [← cancel a' b', hs, hdiff, cancel a b]
    have ha : a' = a := cTwo_eq_cancel R h2a
    rw [ha] at hs
    exact ⟨ha, cAdd_left_cancel R hs⟩
  cases η21'; cases η12'
  simp only [addForm3C, smulForm3C, Form3C.mk.injEq] at hsum_eq hJ_eq
  have c1 := hcomp _ _ _ _ hsum_eq.1 hJ_eq.1
  have c2 := hcomp _ _ _ _ hsum_eq.2.1 hJ_eq.2.1
  have c3 := hcomp _ _ _ _ hsum_eq.2.2.1 hJ_eq.2.2.1
  have c4 := hcomp _ _ _ _ hsum_eq.2.2.2 hJ_eq.2.2.2
  exact ⟨by simp only [η21, Form3C.mk.injEq]; exact ⟨c1.1, c2.1, c3.1, c4.1⟩,
         by simp only [η12, conjForm3C, η21, Form3C.mk.injEq]; exact ⟨c1.2, c2.2, c3.2, c4.2⟩⟩

private theorem real_isType21_iff_zero (η : Form3 R) :
    IsType21 (ofReal3 η) ↔ η = zeroForm3 R := by
  constructor
  · intro h
    cases η
    simp only [IsType21, opJ3, smulForm3C, ofReal3, cOfReal, cMul_cI, cNeg,
      r_neg_zero, Form3C.mk.injEq, ComplexR.mk.injEq] at h
    simp only [zeroForm3, Form3.mk.injEq]
    exact ⟨h.1.2.symm, h.1.1, h.2.2.1.2.symm, h.2.2.1.1⟩
  · intro h
    rw [h]
    simp only [IsType21, opJ3, smulForm3C, ofReal3, zeroForm3, cOfReal, cMul_cI, cNeg, r_neg_zero]

private theorem wedge12_omegaPrime (α : Vec4 R) :
    wedge12 α (omegaPrime R) = ⟨α.x3, α.x4, α.x1, α.x2⟩ := by
  cases α
  simp only [wedge12, omegaPrime, r_mul_zero, r_mul_one, r_neg_zero, R.zero_add, r_add_zero]

private theorem wedge12C_omegaPrime (a : Vec4C R) :
    wedge12C a (ofReal2 (omegaPrime R)) = ⟨a.x3, a.x4, a.x1, a.x2⟩ := by
  cases a
  simp only [wedge12C, ofReal2, omegaPrime, cMul_zero, cMul_one, cNeg_zero, cZero_add, cAdd_zero]

private theorem lefschetz_bijection :
    ∃ invL : Form3 R → Vec4 R,
      (∀ α : Vec4 R, invL (wedge12 α (omegaPrime R)) = α) ∧
      (∀ η : Form3 R, wedge12 (invL η) (omegaPrime R) = η) := by
  refine ⟨fun η => ⟨η.c134, η.c234, η.c123, η.c124⟩, ?_, ?_⟩
  · intro α; rw [wedge12_omegaPrime]
  · intro η; rw [wedge12_omegaPrime]

private theorem lefschetz_type_decomp (α : Vec4 R) :
    let w21 := wedge12C (form1Part10 α) (ofReal2 (omegaPrime R))
    let w12 := wedge12C (form1Part01 α) (ofReal2 (omegaPrime R))
    ofReal3 (wedge12 α (omegaPrime R)) = addForm3C w21 w12 ∧
    IsType21 w21 ∧
    IsType12 w12 ∧
    w12 = conjForm3C w21 := by
  dsimp only
  rw [wedge12_omegaPrime, wedge12C_omegaPrime, wedge12C_omegaPrime]
  cases α
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [ofReal3, addForm3C, form1Part10, form1Part01, cOfReal, cAdd,
      r_half_add_half, r_mul_neg, R.add_left_neg, r_add_right_neg]
  · simp only [IsType21, opJ3, smulForm3C, form1Part10, cMul_cI, cNeg, r_mul_neg, r_neg_neg]
  · simp only [IsType12, opJ3, smulForm3C, form1Part01, cMul_neg_cI]
    simp only [cNeg, r_mul_neg]
  · simp only [conjForm3C, form1Part10, form1Part01, cConj, r_mul_neg, r_neg_neg]

/-! ## Part 4: Tangential Covariant Derivative Splitting (Salamon / Gray–Hervella) -/

private theorem wedge12_sdW2 (p : Vec4 R) :
    wedge12 p (sdW2 R) = ⟨R.neg p.x2, R.neg p.x1, p.x4, p.x3⟩ := by
  cases p
  simp only [wedge12, sdW2, r_mul_zero, r_mul_one, r_mul_neg, r_neg_zero,
    r_neg_neg, R.zero_add, r_add_zero]

private theorem wedge12_sdW3 (q : Vec4 R) :
    wedge12 q (sdW3 R) = ⟨q.x1, R.neg q.x2, R.neg q.x3, q.x4⟩ := by
  cases q
  simp only [wedge12, sdW3, r_mul_zero, r_mul_one, r_neg_zero, R.zero_add, r_add_zero]

private theorem altTangential_eval (p q : Vec4 R) :
    altTangential p q =
      ⟨R.add (R.neg p.x2) q.x1, R.add (R.neg p.x1) (R.neg q.x2),
       R.add p.x4 (R.neg q.x3), R.add p.x3 q.x4⟩ := by
  simp only [altTangential, addForm3, wedge12_sdW2, wedge12_sdW3]

private theorem altTangential_add (p1 p2 q1 q2 : Vec4 R) :
    altTangential (add4 p1 p2) (add4 q1 q2) =
      addForm3 (altTangential p1 q1) (altTangential p2 q2) := by
  cases p1; cases p2; cases q1; cases q2
  simp only [altTangential_eval, add4, addForm3, r_neg_add, r_add_add_add_comm]

private theorem addForm3_zero_left (η : Form3 R) : addForm3 (zeroForm3 R) η = η := by
  cases η; simp only [addForm3, zeroForm3, R.zero_add]

private theorem inner4_neg_left (u v : Vec4 R) : inner4 (neg4 u) v = R.neg (inner4 u v) := by
  cases u; cases v
  simp only [inner4, neg4, r_neg_mul, r_neg_add]

private theorem tangential_splitting (p q : Vec4 R) :
    ∃ pN pE : Vec4 R,
      p = add4 pN pE ∧
      q = add4 (neg4 (acsI pN)) (acsI pE) ∧
      R.add (inner4 pN pE) (inner4 (neg4 (acsI pN)) (acsI pE)) = R.zero ∧
      altTangential pN (neg4 (acsI pN)) = zeroForm3 R ∧
      altTangential p q = altTangential pE (acsI pE) ∧
      ∀ r : Vec4 R,
        altSelfDual r p q = addForm3 (wedge12 r (omegaPrime R)) (altTangential pE (acsI pE)) := by
  let h := R.half
  let pN : Vec4 R :=
    ⟨R.mul h (R.add p.x1 (R.neg q.x2)),
     R.mul h (R.add p.x2 q.x1),
     R.mul h (R.add p.x3 (R.neg q.x4)),
     R.mul h (R.add p.x4 q.x3)⟩
  let pE : Vec4 R :=
    ⟨R.mul h (R.add p.x1 q.x2),
     R.mul h (R.add p.x2 (R.neg q.x1)),
     R.mul h (R.add p.x3 q.x4),
     R.mul h (R.add p.x4 (R.neg q.x3))⟩
  have hp : p = add4 pN pE := by
    cases p; cases q
    simp only [pN, pE, h, add4, Vec4.mk.injEq]
    exact ⟨(r_half_sum_neg_diff R _ _).symm, (r_half_sum_diff R _ _).symm,
           (r_half_sum_neg_diff R _ _).symm, (r_half_sum_diff R _ _).symm⟩
  have hq : q = add4 (neg4 (acsI pN)) (acsI pE) := by
    cases p; cases q
    simp only [pN, pE, h, add4, neg4, acsI, r_neg_neg, Vec4.mk.injEq]
    exact ⟨(r_half_diff_sum R _ _).symm, (r_half_neg_add_half R _ _).symm,
           (r_half_diff_sum R _ _).symm, (r_half_neg_add_half R _ _).symm⟩
  have horth : R.add (inner4 pN pE) (inner4 (neg4 (acsI pN)) (acsI pE)) = R.zero := by
    rw [inner4_neg_left, inner4_acsI, r_add_right_neg]
  have hnij : altTangential pN (neg4 (acsI pN)) = zeroForm3 R := by
    rw [altTangential_eval]
    simp only [neg4, acsI, r_neg_neg, zeroForm3, Form3.mk.injEq]
    exact ⟨R.add_left_neg _, R.add_left_neg _, r_add_right_neg R _, r_add_right_neg R _⟩
  have halt : altTangential p q = altTangential pE (acsI pE) := by
    conv => lhs; rw [hp, hq]
    rw [altTangential_add, hnij, addForm3_zero_left]
  refine ⟨pN, pE, hp, hq, horth, hnij, halt, ?_⟩
  intro r
  simp only [altSelfDual, halt]

private theorem ext_isomorphism :
    ∃ invExt : Form3 R → Vec4 R,
      (∀ p : Vec4 R, invExt (altTangential p (acsI p)) = p) ∧
      (∀ η : Form3 R, altTangential (invExt η) (acsI (invExt η)) = η) := by
  let invExt : Form3 R → Vec4 R := fun η =>
    ⟨R.mul R.half (R.neg η.c124),
     R.mul R.half (R.neg η.c123),
     R.mul R.half η.c234,
     R.mul R.half η.c134⟩
  refine ⟨invExt, ?_, ?_⟩
  · intro p
    cases p
    simp only [invExt, altTangential_eval, acsI, r_neg_add, r_neg_neg,
      r_half_mul_two_x]
  · intro η
    cases η
    simp only [invExt, altTangential_eval, acsI, r_mul_neg, r_neg_neg,
      r_half_add_half]

end RingLemmas

end OMA.P_mo_275100

theorem OMA.solution : type_of% @OMA.S_mo_275100.main := by
  intro R
  exact
    ⟨⟨OMA.P_mo_275100.hodgeStar_invol R,
      OMA.P_mo_275100.inner2_hodgeStar_symm R,
      OMA.P_mo_275100.form2_sd_asd_decomp R⟩,
     ⟨OMA.P_mo_275100.acsI_sq R,
      OMA.P_mo_275100.inner4_acsI R,
      OMA.P_mo_275100.inner4_acsI_eq_omegaPrime R,
      OMA.P_mo_275100.isType20_gen20 R,
      OMA.P_mo_275100.isType02_gen02 R,
      OMA.P_mo_275100.isType11_omegaPrime R,
      OMA.P_mo_275100.hodgeStarC_sd_iff R,
      OMA.P_mo_275100.hodgeStarC_asd_iff R⟩,
     ⟨OMA.P_mo_275100.form3_decomp_real R,
      OMA.P_mo_275100.real_isType21_iff_zero R,
      OMA.P_mo_275100.lefschetz_bijection R,
      OMA.P_mo_275100.lefschetz_type_decomp R⟩,
     ⟨OMA.P_mo_275100.tangential_splitting R,
      OMA.P_mo_275100.ext_isomorphism R⟩⟩
