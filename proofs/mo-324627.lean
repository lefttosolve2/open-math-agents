import OMAStatements.S_mo_324627

namespace OMA.X_mo_324627

open OMA.S_mo_324627
open MvPolynomial Matrix
open scoped BigOperators

private noncomputable def quad : Forms := X 0 * X 1 - X 2 * X 3
private noncomputable def cubic : Forms := X 0^3 + C 2 * X 1^3 + X 2^3 + X 3^3
private noncomputable def quartic : Forms := X 4^4 + X 4 * cubic + quad^2

private theorem quad_homogeneous : quad.IsHomogeneous 2 :=
  ((isHomogeneous_X ℂ (0 : Fin 5)).mul (isHomogeneous_X ℂ 1)).sub
    ((isHomogeneous_X ℂ 2).mul (isHomogeneous_X ℂ 3))

private theorem cubic_homogeneous : cubic.IsHomogeneous 3 := by
  have h₁ (i : Fin 5) : (X i ^ 3 : Forms).IsHomogeneous 3 :=
    isHomogeneous_X_pow i 3
  have h₂ : (C 2 * X 1^3 : Forms).IsHomogeneous 3 := by
    exact (h₁ 1).C_mul 2
  exact (((h₁ 0).add h₂).add (h₁ 2)).add (h₁ 3)

private theorem quartic_homogeneous : quartic.IsHomogeneous 4 := by
  have h₁ : (X 4^4 : Forms).IsHomogeneous 4 := isHomogeneous_X_pow _ _
  exact (h₁.add ((isHomogeneous_X ℂ 4).mul cubic_homogeneous)).add (quad_homogeneous.pow 2)

private def qv (x : Coordinates) : ℂ := x 0 * x 1 - x 2 * x 3
private def cv (x : Coordinates) : ℂ := x 0^3 + 2*x 1^3 + x 2^3 + x 3^3

private def u (x : Coordinates) : Fin 5 → ℂ := ![x 1, x 0, -x 3, -x 2, 0]
private def v (x : Coordinates) : Fin 5 → ℂ := ![3*x 0^2, 6*x 1^2, 3*x 2^2, 3*x 3^2, 0]
private def e : Fin 5 → ℂ := ![0, 0, 0, 0, 1]

private theorem eval_quad (x : Coordinates) : eval x quad = qv x := by
  simp [quad, qv]

private theorem eval_cubic (x : Coordinates) : eval x cubic = cv x := by
  simp [cubic, cv]

private theorem eval_quartic (x : Coordinates) :
    eval x quartic = x 4^4 + x 4 * cv x + qv x^2 := by
  simp [quartic, eval_quad, eval_cubic]

private theorem eval_pderiv_quad (x : Coordinates) (i : Fin 5) :
    eval x (pderiv i quad) = u x i := by
  fin_cases i <;> norm_num [quad, u, pderiv_mul, pderiv_X, Pi.single_apply, Fin.ext_iff, Matrix.cons_val_succ'] 

private theorem eval_pderiv_cubic (x : Coordinates) (i : Fin 5) :
    eval x (pderiv i cubic) = v x i := by
  fin_cases i <;> norm_num [cubic, v, pderiv_mul, pderiv_pow, pderiv_X, pderiv_C, Pi.single_apply, Fin.ext_iff, Matrix.cons_val_succ'] <;> ring

private theorem eval_pderiv_X4 (x : Coordinates) (i : Fin 5) :
    eval x (pderiv i (X 4 : Forms)) = e i := by
  fin_cases i <;> norm_num [e, pderiv_X, Pi.single_apply, Fin.ext_iff, Matrix.cons_val_succ']

private theorem eval_pderiv_quartic (x : Coordinates) (i : Fin 5) :
    eval x (pderiv i quartic) =
      4*x 4^3*e i + e i * cv x + x 4*v x i + 2*qv x*u x i := by
  simp only [quartic, map_add, pderiv_mul, pderiv_pow, RingHom.map_add, RingHom.map_mul,
    RingHom.map_pow, eval_pderiv_quad, eval_pderiv_cubic, eval_pderiv_X4, eval_X, eval_quad, eval_cubic]
  simp [nsmul_eq_mul]
  ring

private def curve : Set Coordinates := {x | x 4 = 0 ∧ qv x = 0 ∧ cv x = 0}

private theorem critical_outside (x : Coordinates) (hs : x 4 ≠ 0)
    (hf : eval x quartic = 0) (hg : ∀ i, eval x (pderiv i quartic) = 0) : False := by
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  let s := x 4
  let Q := qv x
  have hfg : s^4 + s*cv x + Q^2 = 0 := eval_quartic x ▸ hf
  have h0 := hg 0
  have h1 := hg 1
  have h2 := hg 2
  have h3 := hg 3
  have h4 := hg 4
  simp only [eval_pderiv_quartic, e, u, v, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_succ', Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 h3 h4
  change 4*x 4^3*0 + 0*cv x + x 4*(3*x 3^2) + 2*qv x*(-x 2) = 0 at h3
  have hh4 : 4*s^3 + cv x = 0 := by
    simpa [e, u, v, Matrix.cons_val_succ'] using h4
  have hp : Q^2 = 3*s^4 := by linear_combination hfg - s*hh4
  have ha : 3*s*a^2 = -2*Q*b := by
    change 3*x 4*x 0^2 = -2*qv x*x 1
    linear_combination h0
  have hb : 6*s*b^2 = -2*Q*a := by
    change 6*x 4*x 1^2 = -2*qv x*x 0
    linear_combination h1
  have hc : 3*s*c^2 = 2*Q*d := by
    change 3*x 4*x 2^2 = 2*qv x*x 3
    linear_combination h2
  have hd : 3*s*d^2 = 2*Q*c := by
    change 3*x 4*x 3^2 = 2*qv x*x 2
    linear_combination h3
  have hA : a*b = 0 ∨ a*b = (2/3)*s^2 := by
    have hh : (a*b)*(s^2*(18*(a*b)-12*s^2)) = 0 := by
      linear_combination congrArg₂ (· * ·) ha hb + (4*a*b)*hp
    rcases mul_eq_zero.mp hh with h | h
    · exact Or.inl h
    · have h' := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hs)
      exact Or.inr (by linear_combination (1/18)*h')
  have hB : c*d = 0 ∨ c*d = (4/3)*s^2 := by
    have hh : (c*d)*(s^2*(9*(c*d)-12*s^2)) = 0 := by
      linear_combination congrArg₂ (· * ·) hc hd + (4*c*d)*hp
    rcases mul_eq_zero.mp hh with h | h
    · exact Or.inl h
    · have h' := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hs)
      exact Or.inr (by linear_combination (1/9)*h')
  have hQ : Q = a*b - c*d := rfl
  rw [hQ] at hp
  rcases hA with hA | hA <;> rcases hB with hB | hB <;> rw [hA, hB] at hp
  all_goals apply (pow_ne_zero 4 hs)
  · linear_combination (-1/3)*hp
  · linear_combination (-9/11)*hp
  · linear_combination (-9/23)*hp
  · linear_combination (-9/23)*hp

private theorem singular_eq : singularCone quartic = curve := by
  ext x
  constructor
  · rintro ⟨hf, hg⟩
    have h4 : x 4 = 0 := by
      by_contra hn
      exact critical_outside x hn hf hg
    rw [eval_quartic, h4] at hf
    have hq : qv x = 0 := by
      simp only [zero_pow (by decide : 4 ≠ 0), zero_mul, zero_add] at hf
      exact eq_zero_of_pow_eq_zero hf
    have h := hg 4
    simp [eval_pderiv_quartic, h4, hq, e, Matrix.cons_val_succ'] at h
    exact ⟨h4, hq, h⟩
  · rintro ⟨h4,hq,hc⟩
    exact ⟨by simp [eval_quartic, h4, hq], fun i => by
      simp [eval_pderiv_quartic, h4, hq, hc]⟩

private theorem gradient_independent (x : Coordinates) (hx : x ∈ curve) (hn : x ≠ 0)
    (a b : ℂ) (h : ∀ i, a * u x i + b * v x i = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨h4, hq, hc⟩ := hx
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [u, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ',
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 h3
  change a*(-x 2) + b*(3*x 3^2) = 0 at h3
  have hq' : x 0 * x 1 = x 2 * x 3 := sub_eq_zero.mp hq
  by_cases hb : b = 0
  · refine ⟨?_, hb⟩
    by_contra ha
    apply hn
    funext i
    have hz0 : x 0 = 0 := (mul_eq_zero.mp (by simpa [hb] using h1)).resolve_left ha
    have hz1 : x 1 = 0 := (mul_eq_zero.mp (by simpa [hb] using h0)).resolve_left ha
    have hz2 : -x 2 = 0 := (mul_eq_zero.mp (by simpa [hb] using h3)).resolve_left ha
    have hz3 : -x 3 = 0 := (mul_eq_zero.mp (by simpa [hb] using h2)).resolve_left ha
    rw [neg_eq_zero] at hz2 hz3
    fin_cases i <;> first | exact hz0 | exact hz1 | exact hz2 | exact hz3 | exact h4
  · exfalso
    let A := x 0*x 1
    let B := x 2*x 3
    have hab : A = B := hq'
    have hA : A*(18*b^2*A - a^2) = 0 := by
      have h0' : 3*b*x 0^2 = -a*x 1 := by linear_combination h0
      have h1' : 6*b*x 1^2 = -a*x 0 := by linear_combination h1
      dsimp [A]
      linear_combination congrArg₂ (· * ·) h0' h1'
    have hB : B*(9*b^2*B - a^2) = 0 := by
      have h2' : 3*b*x 2^2 = a*x 3 := by linear_combination h2
      have h3' : 3*b*x 3^2 = a*x 2 := by linear_combination h3
      dsimp [B]
      linear_combination congrArg₂ (· * ·) h2' h3'
    have hz : A = 0 := by
      by_contra hne
      have eA := (mul_eq_zero.mp hA).resolve_left hne
      rw [← hab] at hB
      have eB := (mul_eq_zero.mp hB).resolve_left hne
      have hbad : b^2 * A = 0 := by linear_combination (1/9)*eA-(1/9)*eB
      exact hne ((mul_eq_zero.mp hbad).resolve_left (pow_ne_zero _ hb))
    have hz' : B = 0 := hab.symm.trans hz
    have hh0 : x 0 = 0 := by
      rcases mul_eq_zero.mp hz with hh | hh
      · exact hh
      · rw [hh, mul_zero, zero_add] at h0
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hb)).resolve_left (by norm_num))
    have hh1 : x 1 = 0 := by
      rw [hh0, mul_zero, zero_add] at h1
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hb)).resolve_left (by norm_num))
    have hh2 : x 2 = 0 := by
      rcases mul_eq_zero.mp hz' with hh | hh
      · exact hh
      · rw [hh, neg_zero, mul_zero, zero_add] at h2
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hb)).resolve_left (by norm_num))
    have hh3 : x 3 = 0 := by
      rw [hh2, neg_zero, mul_zero, zero_add] at h3
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hb)).resolve_left (by norm_num))
    apply hn
    funext i
    fin_cases i <;> first | exact hh0 | exact hh1 | exact hh2 | exact hh3 | exact h4

private theorem X4_pderiv (i : Fin 5) : pderiv i (X 4 : Forms) = C (e i) := by
  fin_cases i <;> norm_num [e, pderiv_X, Pi.single_apply, Fin.ext_iff, Matrix.cons_val_succ']

private theorem pderiv_quartic (i : Fin 5) :
    pderiv i quartic = C 4 * X 4^3 * C (e i) + C (e i) * cubic +
      X 4 * pderiv i cubic + C 2 * quad * pderiv i quad := by
  simp only [quartic, map_add, pderiv_mul, pderiv_pow, X4_pderiv]
  simp [map_ofNat] <;> ring

private theorem hessian_formula (x : Coordinates) (hx : x ∈ curve) (i j : Fin 5) :
    hessianAt quartic x i j = 2*u x i*u x j + e i*v x j + v x i*e j := by
  obtain ⟨h4, hq, hc⟩ := hx
  change eval x (pderiv i (pderiv j quartic)) = _
  rw [pderiv_quartic j]
  simp only [map_add, pderiv_mul, pderiv_pow, pderiv_C, X4_pderiv, RingHom.map_add,
    RingHom.map_mul, RingHom.map_pow, eval_C, eval_X, eval_quad, eval_cubic, eval_pderiv_quad,
    eval_pderiv_cubic, h4, hq, hc, map_zero, nsmul_eq_mul]
  simp <;> ring

private noncomputable def columns (x : Coordinates) : Matrix (Fin 5) (Fin 3) ℂ :=
  Matrix.of fun i => ![u x i, e i, v x i]

private noncomputable def rows (x : Coordinates) : Matrix (Fin 3) (Fin 5) ℂ :=
  Matrix.of fun i j => ![2*u x j, v x j, e j] i

private theorem hessian_factor (x : Coordinates) (hx : x ∈ curve) :
    hessianAt quartic x = columns x * rows x := by
  ext i j
  rw [hessian_formula x hx, Matrix.mul_apply, Fin.sum_univ_three]
  change 2*u x i*u x j + e i*v x j + v x i*e j =
    u x i*(2*u x j) + e i*v x j + v x i*e j
  ring

private theorem hessian_rank (x : Coordinates) (hx : x ∈ curve) (hn : x ≠ 0) :
    (hessianAt quartic x).rank = 3 := by
  apply le_antisymm
  · rw [hessian_factor x hx]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  obtain ⟨i, hi⟩ : ∃ i : Fin 5, u x i ≠ 0 := by
    by_contra! hh
    exact (by norm_num : (1 : ℂ) ≠ 0) ((gradient_independent x hx hn 1 0
      (fun i => by simp [hh i])).1)
  obtain ⟨j, hj⟩ : ∃ j : Fin 5, u x i*v x j - u x j*v x i ≠ 0 := by
    by_contra! hh
    have h := gradient_independent x hx hn (-v x i) (u x i)
      (fun j => by linear_combination hh j)
    exact hi h.2
  have hi' : i ≠ 4 := by
    rintro rfl
    exact hi (by rfl)
  have hj' : j ≠ 4 := by
    rintro rfl
    exact hj (by simp [u, v, Matrix.cons_val_succ'])
  have he (k : Fin 5) (hk : k ≠ 4) : e k = 0 := by
    fin_cases k <;> first | rfl | exact False.elim (hk rfl)
  let f : Fin 3 → Fin 5 := ![i,j,4]
  have hd : ((hessianAt quartic x).submatrix f f).det =
    -2*(u x i*v x j-u x j*v x i)^2 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, f, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hessian_formula x hx]
    rw [he i hi', he j hj']
    have hu4 : u x 4 = 0 := rfl
    have hv4 : v x 4 = 0 := rfl
    have he4 : e 4 = 1 := rfl
    simp [hu4, hv4, he4]
    ring
  have hdet : IsUnit ((hessianAt quartic x).submatrix f f).det := by
    rw [hd]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ hj))
  have hr := Matrix.rank_submatrix_le (hessianAt quartic x) f f
  rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr hdet), Fintype.card_fin] at hr
  exact hr

private theorem variable_relprime {ι : Type} [DecidableEq ι] {i j : ι} (h : i ≠ j) :
    IsRelPrime (X (R := ℂ) i) (X j) := by
  refine (MvPolynomial.X_prime (i := i)).irreducible.isRelPrime_iff_not_dvd.mpr ?_
  rintro ⟨f, hf⟩
  have he := congrArg (eval (Pi.single j 1 : ι → ℂ)) hf
  simp [Pi.single_eq_of_ne h] at he

private abbrev FourForms := MvPolynomial (Fin 4) ℂ
private noncomputable def q4 : FourForms := X 0 * X 1 - X 2 * X 3
private noncomputable def c4 : FourForms := X 0^3 + C 2 * X 1^3 + X 2^3 + X 3^3

private theorem prime_q4 : Prime q4 := by
  apply Irreducible.prime
  rw [q4, sub_eq_add_neg, mul_comm (X (R := ℂ) 0)]
  apply MvPolynomial.irreducible_mul_X_add
  · exact X_ne_zero _
  · simp [vars_X, Fin.ext_iff]
  · have h := vars_mul (X (R := ℂ) (2 : Fin 4)) (X 3)
    have hh : (0 : Fin 4) ∉ (X (R := ℂ) 2).vars ∪ (X (R := ℂ) 3).vars := by
      norm_num [vars_X, Fin.ext_iff]
    exact fun h0 => hh (h (by simpa using h0))
  · exact ((variable_relprime (i := (1 : Fin 4)) (j := 2) (by decide)).mul_right
      (variable_relprime (i := (1 : Fin 4)) (j := 3) (by decide))).neg_right

private theorem q4_degree : q4.totalDegree = 2 :=
  (((isHomogeneous_X ℂ (0 : Fin 4)).mul (isHomogeneous_X ℂ 1)).sub
    ((isHomogeneous_X ℂ 2).mul (isHomogeneous_X ℂ 3))).totalDegree prime_q4.ne_zero

private theorem q4_not_dvd_c4 : ¬ q4 ∣ c4 := by
  rintro ⟨p, hp⟩
  have h := congrArg (eval (![1,0,0,0] : Fin 4 → ℂ)) hp
  have hz : (![1,0,0,0] : Fin 4 → ℂ) 3 = 0 := rfl
  norm_num [q4, c4, hz, Matrix.cons_val_two, Matrix.cons_val_succ'] at h

private noncomputable def rotate5 : Fin 5 ≃ Fin 5 := Equiv.addRight 1

private noncomputable def exposeLast : Forms ≃ₐ[ℂ] Polynomial FourForms :=
  (MvPolynomial.renameEquiv ℂ rotate5).trans (MvPolynomial.finSuccEquiv ℂ 4)

private theorem exposeLast_low (i : Fin 4) (hi : i.castSucc + 1 = i.succ) :
    exposeLast (X i.castSucc) = Polynomial.C (X i) := by
  simp only [exposeLast, AlgEquiv.trans_apply, renameEquiv_apply, rename_X]
  have h : rotate5 i.castSucc = i.succ := hi
  rw [h, finSuccEquiv_X_succ]

private theorem exposeLast_top : exposeLast (X 4) = Polynomial.X := by
  simp only [exposeLast, AlgEquiv.trans_apply, renameEquiv_apply, rename_X]
  rw [show rotate5 (4 : Fin 5) = 0 from by decide, finSuccEquiv_X_zero]

private theorem exposeLast_X0 : exposeLast (X 0) = Polynomial.C (X 0) :=
  exposeLast_low 0 (by decide)

private theorem exposeLast_X1 : exposeLast (X 1) = Polynomial.C (X 1) :=
  exposeLast_low 1 (by decide)

private theorem exposeLast_X2 : exposeLast (X 2) = Polynomial.C (X 2) :=
  exposeLast_low 2 (by decide)

private theorem exposeLast_X3 : exposeLast (X 3) = Polynomial.C (X 3) :=
  exposeLast_low 3 (by decide)

private theorem exposeLast_quartic :
    exposeLast quartic = Polynomial.X^4 + Polynomial.X * Polynomial.C c4 + Polynomial.C (q4^2) := by
  simp only [quartic, quad, cubic, q4, c4, map_add, map_mul, map_sub, map_pow,
    exposeLast_top, exposeLast_X0, exposeLast_X1, exposeLast_X2, exposeLast_X3,
    ]
  have hh (r : ℂ) : exposeLast (C r) = Polynomial.C (C r) := by
    exact exposeLast.commutes r
  simp [hh]

private theorem quartic_ne : quartic ≠ 0 := by
  intro h
  have hh := congrArg (fun p : Forms => (exposeLast p).coeff 4) h
  rw [exposeLast_quartic, map_zero] at hh
  norm_num [-map_pow] at hh

private theorem degree_exposeLast {p : Forms} {i : ℕ} (h : (exposeLast p).coeff i ≠ 0) :
    ((exposeLast p).coeff i).totalDegree + i ≤ p.totalDegree := by
  have hh := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le (p.rename rotate5) i h
  exact hh.trans (MvPolynomial.totalDegree_rename_le _ _)

private theorem degree_mono_dvd {p q : FourForms} (hq : q ≠ 0) (h : p ∣ q) :
    p.totalDegree ≤ q.totalDegree := by
  obtain ⟨r,rfl⟩ := h
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hq) (right_ne_zero_of_mul hq)]
  omega

private theorem degree_associated {p q : FourForms} (h : Associated p q) (hq : q ≠ 0) :
    p.totalDegree = q.totalDegree := by
  have hp : p ≠ 0 := by
    intro hp
    have hh := h.dvd
    rw [hp, zero_dvd_iff] at hh
    exact hq hh
  exact (degree_mono_dvd hq h.dvd).antisymm (degree_mono_dvd hp h.symm.dvd)

private theorem unit_of_degree_zero {p : Forms} (hp : p ≠ 0) (h : p.totalDegree = 0) :
    IsUnit p := by
  have he := totalDegree_eq_zero_iff_eq_C.mp h
  rw [he]
  exact IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.mpr (fun ha => hp (by rw [he, ha, map_zero])))

private theorem q4_pow_degree (k : ℕ) : (q4^k).totalDegree = k*2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero k prime_q4.ne_zero)
      prime_q4.ne_zero, ih, q4_degree]
    omega

private theorem irreducible_quartic : Irreducible quartic := by
  classical
  have hdeg : quartic.totalDegree = 4 := quartic_homogeneous.totalDegree quartic_ne
  refine ⟨?_, ?_⟩
  · intro h
    have hh := (isUnit_iff_totalDegree_of_isReduced.mp h).2
    omega
  intro a b hab
  have ha : a ≠ 0 := fun h => quartic_ne (by simp [hab, h])
  have hb : b ≠ 0 := fun h => quartic_ne (by simp [hab, h])
  have hsum : a.totalDegree + b.totalDegree = 4 := by
    rw [← totalDegree_mul_of_isDomain ha hb, ← hab, hdeg]
  by_contra! h
  have haDeg : 0 < a.totalDegree := Nat.pos_of_ne_zero (fun he => h.1 (unit_of_degree_zero ha he))
  have hbDeg : 0 < b.totalDegree := Nat.pos_of_ne_zero (fun he => h.2 (unit_of_degree_zero hb he))
  let p := exposeLast a
  let q := exposeLast b
  have he : Polynomial.X^4 + Polynomial.X * Polynomial.C c4 + Polynomial.C (q4^2) = p*q := by
    rw [← exposeLast_quartic, hab]
    exact map_mul _ _ _
  have h0 := congrArg (fun f : Polynomial FourForms => f.coeff 0) he
  have h1 := congrArg (fun f : Polynomial FourForms => f.coeff 1) he
  norm_num [Polynomial.mul_coeff_zero, -map_pow] at h0
  norm_num [Polynomial.mul_coeff_one, -map_pow] at h1
  have hp0 : p.coeff 0 ≠ 0 := left_ne_zero_of_mul (h0 ▸ pow_ne_zero 2 prime_q4.ne_zero)
  have hq0 : q.coeff 0 ≠ 0 := right_ne_zero_of_mul (h0 ▸ pow_ne_zero 2 prime_q4.ne_zero)
  have hpdeg := degree_exposeLast (p := a) hp0
  have hqdeg := degree_exposeLast (p := b) hq0
  have hpqdeg : (p.coeff 0).totalDegree + (q.coeff 0).totalDegree = 4 := by
    rw [← totalDegree_mul_of_isDomain hp0 hq0, ← h0, q4_pow_degree]
  obtain ⟨k,hk, hass⟩ := (dvd_prime_pow prime_q4 2).mp ⟨q.coeff 0, h0⟩
  obtain ⟨l,hl, hbss⟩ := (dvd_prime_pow prime_q4 2).mp
    ⟨p.coeff 0, h0.trans (mul_comm _ _)⟩
  have hpa := degree_associated hass (pow_ne_zero _ prime_q4.ne_zero)
  have hqa := degree_associated hbss (pow_ne_zero _ prime_q4.ne_zero)
  rw [q4_pow_degree] at hpa hqa
  change (p.coeff 0).totalDegree ≤ a.totalDegree at hpdeg
  change (q.coeff 0).totalDegree ≤ b.totalDegree at hqdeg
  change (p.coeff 0).totalDegree = k * 2 at hpa
  change (q.coeff 0).totalDegree = l * 2 at hqa
  have hk1 : k = 1 := by omega
  have hl1 : l = 1 := by omega
  rw [hk1, pow_one] at hass
  rw [hl1, pow_one] at hbss
  apply q4_not_dvd_c4
  rw [h1]
  exact dvd_add (dvd_mul_of_dvd_left hass.symm.dvd _) (dvd_mul_of_dvd_right hbss.symm.dvd _)

private abbrev ThreeForms := MvPolynomial (Fin 3) ℂ

private noncomputable def linearPrime : ThreeForms := X 0 + X 1
private noncomputable def coefA : ThreeForms := X 0^3 + X 1^3
private noncomputable def coefB : ThreeForms := X 0^3 + C 2 * X 1^3
private noncomputable def coefResidual : ThreeForms :=
  (X 0^2 - X 0 * X 1 + X 1^2) * X 2^3

private theorem linear_prime : Prime linearPrime := by
  apply Irreducible.prime
  have h := MvPolynomial.irreducible_mul_X_add (1 : ThreeForms) (X 1) 0
    one_ne_zero (by simp) (by simp [vars_X]) isRelPrime_one_left
  simpa [linearPrime] using h

private theorem not_dvd_at {n : ℕ} {p q : MvPolynomial (Fin n) ℂ}
    (x : Fin n → ℂ) (hp : eval x p = 0) (hq : eval x q ≠ 0) : ¬ p ∣ q := by
  rintro ⟨r,hr⟩
  apply hq
  simp [hr, hp]

private theorem coefB_ne : coefB ≠ 0 := by
  intro h
  have hh := congrArg (eval (![-1,1,1] : Fin 3 → ℂ)) h
  norm_num [coefB, Matrix.cons_val_two] at hh

private theorem prime_nodvd_B : ¬ linearPrime ∣ coefB :=
  not_dvd_at ![-1,1,1] (by norm_num [linearPrime]) (by norm_num [coefB])

private theorem prime_square_nodvd_A : ¬ linearPrime^2 ∣ coefA * X 2^3 := by
  have hprod : coefA * X 2^3 = linearPrime * coefResidual := by
    unfold coefA linearPrime coefResidual
    ring
  rw [hprod, pow_two, mul_dvd_mul_iff_left linear_prime.ne_zero]
  exact not_dvd_at ![-1,1,1] (by norm_num [linearPrime])
    (by norm_num [coefResidual, Matrix.cons_val_two])

private theorem A_B_relprime : IsRelPrime coefA coefB := by
  intro d hA hB
  have hq : d ∣ (X (R := ℂ) (1 : Fin 3))^3 := by
    have h : coefB - coefA = X 1^3 := by
      have h2 : (C 2 : ThreeForms) = 2 := map_ofNat MvPolynomial.C 2
      rw [coefB, coefA, h2]
      ring
    exact h ▸ dvd_sub hB hA
  have hp : d ∣ (X (R := ℂ) (0 : Fin 3))^3 := by
    have h : coefA - X 1^3 = X 0^3 := by unfold coefA; ring
    exact h ▸ dvd_sub hA hq
  exact ((variable_relprime (i := (0 : Fin 3)) (j := 1) (by decide)).pow_left.pow_right hp hq)

private theorem B_V0_relprime : IsRelPrime coefB ((X (R := ℂ) (2 : Fin 3))^3) := by
  apply IsRelPrime.pow_right
  apply IsRelPrime.symm
  apply (MvPolynomial.X_prime (i := (2 : Fin 3))).irreducible.isRelPrime_iff_not_dvd.mpr
  exact not_dvd_at ![1,0,0] (by simp [Matrix.cons_val_two]) (by norm_num [coefB])

private noncomputable def Dpoly : Polynomial ThreeForms :=
  Polynomial.C coefB * Polynomial.X^3 + Polynomial.C (coefA * X 2^3)

private theorem Dpoly_coeff (n : ℕ) : Dpoly.coeff n =
    (if n = 3 then coefB else 0) + (if n = 0 then coefA * X 2^3 else 0) := by
  simp only [Dpoly, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]

private theorem Dpoly_degree : Dpoly.natDegree = 3 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · apply (Polynomial.natDegree_add_le _ _).trans
    rw [Polynomial.natDegree_C_mul_X_pow _ _ coefB_ne, Polynomial.natDegree_C]
    decide
  · simpa [Dpoly_coeff] using coefB_ne

private theorem Dpoly_irred : Irreducible Dpoly := by
  let J : Ideal ThreeForms := Ideal.span {linearPrime}
  have hJ : J.IsPrime := Ideal.isPrime_span_singleton_of_prime linear_prime
  have hdeg : Dpoly.degree = 3 := by
    rw [Polynomial.degree_eq_natDegree (fun h => coefB_ne (by
      have h' := congrArg (fun p : Polynomial ThreeForms => p.coeff 3) h
      simpa [Dpoly_coeff] using h')), Dpoly_degree]
    rfl
  refine Polynomial.irreducible_of_eisenstein_criterion hJ ?_ ?_ ?_ ?_ ?_
  · rw [Polynomial.leadingCoeff, Dpoly_degree, Dpoly_coeff]
    simpa [J, Ideal.mem_span_singleton] using prime_nodvd_B
  · intro n hn
    rw [hdeg] at hn
    have hn' : n < 3 := by exact_mod_cast hn
    rw [Dpoly_coeff, if_neg hn'.ne, zero_add]
    split_ifs
    · apply Ideal.mem_span_singleton.mpr
      refine ⟨coefResidual, ?_⟩
      unfold coefA coefResidual linearPrime
      ring
    · exact Ideal.zero_mem _
  · rw [hdeg]
    decide
  · rw [Dpoly_coeff]
    simpa [J, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using prime_square_nodvd_A
  · rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    have h := (Polynomial.C_dvd_iff_dvd_coeff _ _).mp hr
    exact (A_B_relprime.symm.mul_right B_V0_relprime)
      (by simpa [Dpoly_coeff] using h 3) (by simpa [Dpoly_coeff] using h 0)

private noncomputable def D : FourForms :=
  (X 1^3 + C 2 * X 2^3)*X 0^3 + (X 1^3 + X 2^3)*X 3^3

private theorem prime_D : Prime D := by
  apply Irreducible.prime
  let e := MvPolynomial.finSuccEquiv ℂ 3
  have he : e D = Dpoly := by
    have h1 : e (X (1 : Fin 4)) = Polynomial.C (X (0 : Fin 3)) :=
      finSuccEquiv_X_succ (R := ℂ) (j := (0 : Fin 3))
    have h2 : e (X (2 : Fin 4)) = Polynomial.C (X (1 : Fin 3)) :=
      finSuccEquiv_X_succ (R := ℂ) (j := (1 : Fin 3))
    have h3 : e (X (3 : Fin 4)) = Polynomial.C (X (2 : Fin 3)) :=
      finSuccEquiv_X_succ (R := ℂ) (j := (2 : Fin 3))
    have h0 : e (X (0 : Fin 4)) = Polynomial.X := finSuccEquiv_X_zero (R := ℂ) (n := 3)
    have hc : e (C 2) = Polynomial.C (C 2) := e.commutes 2
    simp [D, Dpoly, coefA, coefB, h0, h1, h2, h3, hc]
  exact Irreducible.of_map (f := e) (he.symm ▸ Dpoly_irred)

private noncomputable def segreImages : Fin 5 → FourForms :=
  ![X 1 * X 3, X 2 * X 0, X 1 * X 0, X 2 * X 3, 0]

private noncomputable def segre : Forms →ₐ[ℂ] FourForms := aeval segreImages

private def param (z : Fin 4 → ℂ) : Coordinates :=
  ![z 1 * z 3, z 2 * z 0, z 1 * z 0, z 2 * z 3, 0]

private theorem param_eval (z : Fin 4 → ℂ) (p : Forms) :
    eval z (segre p) = eval (param z) p := by
  have h : (aeval z).comp segre = aeval (param z) := by
    ext i
    rw [AlgHom.comp_apply, segre, aeval_X, aeval_X]
    fin_cases i <;> simp [segreImages, param, Matrix.cons_val_succ', Fin.ext_iff]
  exact DFunLike.congr_fun h p

private theorem segre_cubic : segre cubic = D := by
  have hc : segre (C 2) = C 2 := segre.commutes 2
  simp only [cubic, map_add, map_pow, map_mul, hc, show ∀ i, segre (X i) = segreImages i
    from fun i => aeval_X segreImages i]
  change (X 1*X 3)^3 + C 2*(X 2*X 0)^3 + (X 1*X 0)^3 + (X 2*X 3)^3 = D
  unfold D
  ring

private theorem param_quad (z : Fin 4 → ℂ) : qv (param z) = 0 := by
  change z 1*z 3*(z 2*z 0) - z 1*z 0*(z 2*z 3) = 0
  ring

private theorem param_cub (z : Fin 4 → ℂ) : cv (param z) = eval z D := by
  rw [← segre_cubic, param_eval, eval_cubic]

private theorem quad_param_surjective (x : Coordinates) (h4 : x 4 = 0) (hq : qv x = 0) :
    ∃ z : Fin 4 → ℂ, param z = x := by
  have hh : x 0 * x 1 = x 2 * x 3 := sub_eq_zero.mp hq
  by_cases h0 : x 0 = 0
  · rw [h0, zero_mul] at hh
    rcases mul_eq_zero.mp hh.symm with h2 | h3
    · refine ⟨![x 1, 0, 1, x 3], ?_⟩
      funext i
      fin_cases i
      · change (0 : ℂ)*x 3 = x 0; simp [h0]
      · change (1 : ℂ)*x 1 = x 1; simp
      · change (0 : ℂ)*x 1 = x 2; simp [h2]
      · change (1 : ℂ)*x 3 = x 3; simp
      · exact h4.symm
    · refine ⟨![1, x 2, x 1, 0], ?_⟩
      funext i
      fin_cases i
      · change x 2 * 0 = x 0; simp [h0]
      · change x 1 * 1 = x 1; simp
      · change x 2 * 1 = x 2; simp
      · change x 1 * 0 = x 3; simp [h3]
      · exact h4.symm
  · refine ⟨![x 2 / x 0, x 0, x 3, 1], ?_⟩
    funext i
    fin_cases i
    · change x 0 * 1 = x 0; simp
    · change x 3*(x 2/x 0) = x 1
      rw [← mul_div_assoc, mul_comm (x 3), div_eq_iff h0, mul_comm (x 1), ← hh]
    · change x 0 * (x 2 / x 0) = x 2
      rw [mul_comm, div_mul_cancel₀ _ h0]
    · change x 3 * 1 = x 3; simp
    · exact h4.symm

private noncomputable def J : Ideal FourForms := Ideal.span {D}
private theorem J_prime : J.IsPrime := Ideal.isPrime_span_singleton_of_prime prime_D
private noncomputable def Z : Set (Fin 4 → ℂ) := MvPolynomial.zeroLocus ℂ J

private theorem mem_Z (z : Fin 4 → ℂ) : z ∈ Z ↔ eval z D = 0 := by
  constructor
  · intro hz
    exact hz D (Ideal.mem_span_singleton_self _)
  · intro hz p hp
    obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hp
    change eval z (D*q) = 0
    simp [hz]

private theorem param_in (z : Fin 4 → ℂ) (hz : z ∈ Z) : param z ∈ curve :=
  ⟨rfl, param_quad z, (param_cub z).trans ((mem_Z z).mp hz)⟩

private theorem param_onto (x : Coordinates) (hx : x ∈ curve) :
    ∃ z ∈ Z, param z = x := by
  obtain ⟨h4,hq,hc⟩ := hx
  obtain ⟨z, rfl⟩ := quad_param_surjective x h4 hq
  exact ⟨z, (mem_Z z).mpr ((param_cub z).symm.trans hc), rfl⟩

private theorem evaluationOn_apply {S : Set Coordinates} (p : Forms) (x : S) :
    evaluationOn S p x = eval x.val p := by
  have h : ((Pi.evalAlgHom ℂ (fun _ : S => ℂ) x).comp (evaluationOn S)) = aeval x.val := by
    ext i
    simp [evaluationOn]
  exact DFunLike.congr_fun h p

private theorem segre_vanishing (p : Forms) :
    p ∈ RingHom.ker (evaluationOn curve).toRingHom ↔ segre p ∈ J := by
  have he : J = MvPolynomial.vanishingIdeal ℂ Z := by
    erw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, J_prime.radical]
  rw [he]
  constructor
  · intro hp z hz
    change eval z (segre p) = 0
    rw [param_eval]
    have hh : evaluationOn curve p = 0 := hp
    rw [← evaluationOn_apply p ⟨param z, param_in z hz⟩, hh]; rfl
  · intro hp
    change evaluationOn curve p = 0
    funext x
    obtain ⟨z,hz, heq⟩ := param_onto x.val x.prop
    rw [evaluationOn_apply, ← heq, ← param_eval]
    exact hp z hz

private theorem curve_prime : (RingHom.ker (evaluationOn curve).toRingHom).IsPrime := by
  have h : RingHom.ker (evaluationOn curve).toRingHom = J.comap segre.toRingHom :=
    Ideal.ext segre_vanishing
  rw [h]
  exact J_prime.comap _

private def bw : Fin 4 → ℕ × ℕ := ![(0,1),(1,0),(1,0),(0,1)]

private theorem weight_formula (s : Fin 4 →₀ ℕ) :
    Finsupp.weight bw s = (s 1 + s 2, s 0 + s 3) := by
  rw [Finsupp.weight_eq_sum, Fin.sum_univ_four]
  apply Prod.ext <;> simp [bw, Prod.smul_mk, Prod.add_def, Matrix.cons_val_two,
    nsmul_eq_mul]

private abbrev B (m : ℕ) : Submodule ℂ FourForms :=
  weightedHomogeneousSubmodule ℂ bw (m,m)

private abbrev Exponents (m : ℕ) := {s : Fin 4 →₀ ℕ // Finsupp.weight bw s = (m,m)}

private theorem exponent_sums {m : ℕ} (s : Exponents m) :
    s.val 1 + s.val 2 = m ∧ s.val 0 + s.val 3 = m := by
  have h := s.prop
  rw [weight_formula, Prod.mk.injEq] at h
  exact h

private noncomputable def exponentsEquiv (m : ℕ) : Exponents m ≃ Fin (m+1) × Fin (m+1) where
  toFun s :=
    (⟨s.val 2, by have h := (exponent_sums s).1; omega⟩,
      ⟨s.val 0, by have h := (exponent_sums s).2; omega⟩)
  invFun ij := ⟨Finsupp.equivFunOnFinite.symm ![ij.2.val,m-ij.1.val,ij.1.val,m-ij.2.val], by
    rw [weight_formula]
    change (m-ij.1.val+ij.1.val, ij.2.val+(m-ij.2.val)) = (m,m)
    have hi := ij.1.isLt
    have hj := ij.2.isLt
    congr 1 <;> omega⟩
  left_inv s := by
    apply Subtype.ext
    ext i
    obtain ⟨h1,h2⟩ := exponent_sums s
    fin_cases i
    · rfl
    · change m-s.val 2 = s.val 1
      omega
    · rfl
    · change m-s.val 0 = s.val 3
      omega
  right_inv ij := by
    apply Prod.ext <;> apply Fin.ext <;> rfl

private noncomputable instance exponentFintype (m : ℕ) : Fintype (Exponents m) :=
  Fintype.ofEquiv _ (exponentsEquiv m).symm

private noncomputable def bBasis (m : ℕ) : Module.Basis (Exponents m) ℂ (B m) := by
  unfold B
  rw [weightedHomogeneousSubmodule_eq_finsupp_supported]
  exact basisRestrictSupport ℂ _

private instance bFinite (m : ℕ) : Module.Finite ℂ (B m) :=
  Module.Finite.of_basis (bBasis m)

private theorem bFinrank (m : ℕ) : Module.finrank ℂ (B m) = (m+1)^2 := by
  rw [Module.finrank_eq_card_basis (bBasis m), Fintype.card_congr (exponentsEquiv m),
    Fintype.card_prod, Fintype.card_fin, pow_two]

private theorem segreImages_weight (i : Fin 5) :
    (segreImages i).IsWeightedHomogeneous bw (1,1) := by
  have h := fun j => isWeightedHomogeneous_X (R := ℂ) bw j
  fin_cases i
  · exact (h 1).mul (h 3)
  · exact (h 2).mul (h 0)
  · exact (h 1).mul (h 0)
  · exact (h 2).mul (h 3)
  · exact isWeightedHomogeneous_zero ℂ bw (1,1)

private theorem segre_weight {m : ℕ} {p : Forms} (hp : p.IsHomogeneous m) :
    (segre p).IsWeightedHomogeneous bw (m,m) := by
  classical
  nth_rw 1 [as_sum p]
  rw [map_sum]
  apply IsWeightedHomogeneous.sum
  intro d hd
  change (aeval segreImages (monomial d (coeff d p))).IsWeightedHomogeneous bw (m,m)
  rw [aeval_monomial]
  have hm : d.degree = m := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.mp hd)
  have hweight : (∑ i ∈ d.support, d i • ((1,1) : ℕ × ℕ)) = (m,m) := by
    apply Prod.ext
    · simpa [Finsupp.degree_apply, Prod.fst_sum, nsmul_eq_mul] using hm
    · simpa [Finsupp.degree_apply, Prod.snd_sum, nsmul_eq_mul] using hm
  have hprod := IsWeightedHomogeneous.prod d.support (fun i => segreImages i ^ d i)
    (fun i => d i • ((1,1) : ℕ × ℕ)) (fun i _ => (segreImages_weight i).pow (d i))
  rw [hweight] at hprod
  exact hprod.C_mul _

private theorem segre_monomial_onto {m : ℕ} (s : Exponents m) :
    ∃ p : Forms, p.IsHomogeneous m ∧ segre p = monomial s.val 1 := by
  classical
  let i := s.val 2
  let j := s.val 0
  let a := m - max i j
  let b := min i j
  let c := j - b
  let d := i - b
  have hi : s.val 1 + i = m := (exponent_sums s).1
  have hj : j + s.val 3 = m := (exponent_sums s).2
  have habcd : a+b+c+d = m := by dsimp [a,b,c,d]; omega
  have h0 : b+c = s.val 0 := by dsimp [b,c,j]; omega
  have h1 : a+c = s.val 1 := by dsimp [a,b,c]; omega
  have h2 : b+d = s.val 2 := by dsimp [b,d,i]; omega
  have h3 : a+d = s.val 3 := by dsimp [a,b,d]; omega
  refine ⟨X 0^a * X 1^b * X 2^c * X 3^d, ?_, ?_⟩
  · rw [← habcd]
    exact ((((isHomogeneous_X_pow _ _).mul (isHomogeneous_X_pow _ _)).mul
      (isHomogeneous_X_pow _ _)).mul (isHomogeneous_X_pow _ _))
  · simp only [map_mul, map_pow, show ∀ i, segre (X i) = segreImages i
      from fun i => aeval_X segreImages i, monomial_eq, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun i => pow_zero (X i : FourForms)), Fin.prod_univ_four]
    change (X 1*X 3)^a * (X 2*X 0)^b * (X 1*X 0)^c * (X 2*X 3)^d =
      X 0^(s.val 0) * X 1^(s.val 1) * X 2^(s.val 2) * X 3^(s.val 3)
    rw [← h0, ← h1, ← h2, ← h3]
    simp only [mul_pow, pow_add]
    ac_rfl

private theorem segre_image (m : ℕ) :
    (homogeneousSubmodule (Fin 5) ℂ m).map segre.toLinearMap = B m := by
  apply le_antisymm
  · rintro _ ⟨p,hp,rfl⟩
    exact segre_weight hp
  · unfold B
    rw [weightedHomogeneousSubmodule_eq_finsupp_supported]
    change restrictSupport ℂ _ ≤ _
    rw [restrictSupport_eq_span, Submodule.span_le]
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨p,hp,he⟩ := segre_monomial_onto (m := m) ⟨s,hs⟩
    exact ⟨p,hp,he⟩

private theorem D_weight : D.IsWeightedHomogeneous bw (3,3) :=
  segre_cubic ▸ segre_weight cubic_homogeneous

private noncomputable def evalOnZ : FourForms →ₐ[ℂ] (Z → ℂ) :=
  aeval (fun i z => z.val i)

private theorem evalOnZ_apply (p : FourForms) (z : Z) : evalOnZ p z = eval z.val p := by
  have h : ((Pi.evalAlgHom ℂ (fun _ : Z => ℂ) z).comp evalOnZ) = aeval z.val := by
    ext i
    simp [evalOnZ]
  exact DFunLike.congr_fun h p

private noncomputable abbrev evalB (m : ℕ) : B m →ₗ[ℂ] (Z → ℂ) :=
  evalOnZ.toLinearMap.comp (B m).subtype

private theorem component_mul_D {m : ℕ} (hm : 3 ≤ m) (g : FourForms) :
    weightedHomogeneousComponent bw (m,m) (D*g) =
      D * weightedHomogeneousComponent bw (m-3,m-3) g := by
  classical
  ext1 s
  rw [coeff_weightedHomogeneousComponent, coeff_mul, coeff_mul]
  have hterm (t : (Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ))
      (ht : t ∈ Finset.HasAntidiagonal.antidiagonal s) (hD : coeff t.1 D ≠ 0) :
      Finsupp.weight bw s = (m,m) ↔ Finsupp.weight bw t.2 = (m-3,m-3) := by
    have he : t.1 + t.2 = s := Finset.HasAntidiagonal.mem_antidiagonal.mp ht
    rw [← he, map_add, D_weight hD]
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add]
    omega
  by_cases h : Finsupp.weight bw s = (m,m)
  · rw [if_pos h]
    apply Finset.sum_congr rfl
    intro t ht
    rw [coeff_weightedHomogeneousComponent]
    by_cases hd : coeff t.1 D = 0
    · simp [hd]
    · rw [if_pos ((hterm t ht hd).mp h)]
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro t ht
    rw [coeff_weightedHomogeneousComponent]
    by_cases hd : coeff t.1 D = 0
    · simp [hd]
    · rw [if_neg (fun hw => h ((hterm t ht hd).mpr hw)), mul_zero]

private theorem evalB_ker_rank {m : ℕ} (hm : 3 ≤ m) :
    Module.finrank ℂ (evalB m).ker = (m-3+1)^2 := by
  have hdegree : 3 + (m-3) = m := by omega
  let f : B (m-3) →ₗ[ℂ] (evalB m).ker :=
    { toFun := fun g => ⟨⟨D * g.val, by
        have h := D_weight.mul (show g.val.IsWeightedHomogeneous bw (m-3,m-3) from g.prop)
        change (D * g.val).IsWeightedHomogeneous bw (m,m)
        simpa only [Prod.add_def, hdegree] using h⟩, by
        change evalOnZ (D * g.val) = 0
        funext z
        rw [evalOnZ_apply, map_mul, (mem_Z z.val).mp z.prop, zero_mul]
        rfl⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        apply Subtype.ext
        exact mul_add _ _ _
      map_smul' := by
        intro c g
        apply Subtype.ext
        apply Subtype.ext
        exact mul_smul_comm _ _ _ }
  have hinj : Function.Injective f := by
    intro g k h
    apply Subtype.ext
    exact mul_left_cancel₀ prime_D.ne_zero
      (congrArg (fun p : (evalB m).ker => p.val.val) h)
  have hsurj : Function.Surjective f := by
    intro p
    have hv : p.val.val ∈ MvPolynomial.vanishingIdeal ℂ Z := by
      intro z hz
      have h : evalOnZ p.val.val = 0 := p.prop
      change eval z p.val.val = 0
      rw [← evalOnZ_apply p.val.val ⟨z,hz⟩, h]
      rfl
    have he : J = MvPolynomial.vanishingIdeal ℂ Z := by
      erw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, J_prime.radical]
    rw [← he] at hv
    obtain ⟨g,hg⟩ := Ideal.mem_span_singleton.mp hv
    refine ⟨⟨weightedHomogeneousComponent bw (m-3,m-3) g,
      weightedHomogeneousComponent_mem _ _ _⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change D * weightedHomogeneousComponent bw (m-3,m-3) g = p.val.val
    rw [← component_mul_D hm, ← hg]
    exact weightedHomogeneousComponent_eq_self p.val.prop
  rw [← (LinearEquiv.ofBijective f ⟨hinj,hsurj⟩).finrank_eq, bFinrank]

private def liftParam (z : Z) : curve :=
  ⟨param z.val, param_in z.val z.prop⟩

private theorem liftParam_onto : Function.Surjective liftParam := by
  intro x
  obtain ⟨z,hz,hzx⟩ := param_onto x.val x.prop
  exact ⟨⟨z,hz⟩, Subtype.ext hzx⟩

private abbrev pullback : (curve → ℂ) →ₗ[ℂ] (Z → ℂ) :=
  LinearMap.funLeft ℂ ℂ liftParam

private theorem pullback_injective : Function.Injective pullback := by
  intro f g h
  funext x
  obtain ⟨z,rfl⟩ := liftParam_onto x
  exact congrFun h z

private theorem pullback_eval (p : Forms) :
    pullback (evaluationOn curve p) = evalOnZ (segre p) := by
  funext z
  change evaluationOn curve p (liftParam z) = evalOnZ (segre p) z
  rw [evaluationOn_apply, evalOnZ_apply, param_eval]
  rfl

private noncomputable abbrev evalH (m : ℕ) : homogeneousSubmodule (Fin 5) ℂ m →ₗ[ℂ] (curve → ℂ) :=
  (evaluationOn curve).toLinearMap.comp (homogeneousSubmodule (Fin 5) ℂ m).subtype

private theorem pullback_range (m : ℕ) : (evalH m).range.map pullback = (evalB m).range := by
  ext f
  constructor
  · rintro ⟨_, ⟨p,rfl⟩, rfl⟩
    refine ⟨⟨segre p.val, segre_weight p.prop⟩, ?_⟩
    exact (pullback_eval p.val).symm
  · rintro ⟨q,rfl⟩
    let p0 : FourForms := q.val
    have hq : p0 ∈ (homogeneousSubmodule (Fin 5) ℂ m).map segre.toLinearMap :=
      (segre_image m).symm ▸ (show p0 ∈ B m from q.prop)
    obtain ⟨p,hp,he⟩ := hq
    refine ⟨evalH m ⟨p,hp⟩, ⟨⟨p,hp⟩,rfl⟩, ?_⟩
    change pullback (evaluationOn curve p) = evalOnZ q.val
    rw [pullback_eval, show segre p = q.val from he]

private theorem hilbert_curve {m : ℕ} (hm : 3 ≤ m) :
    hilbertFunction curve m + 4 = 6*m + 1 := by
  have he : hilbertFunction curve m = Module.finrank ℂ (evalB m).range := by
    change Module.finrank ℂ (evalH m).range = _
    rw [← pullback_range]
    exact (Submodule.equivMapOfInjective pullback pullback_injective _).finrank_eq
  have hr := (evalB m).finrank_range_add_finrank_ker
  rw [evalB_ker_rank hm, bFinrank] at hr
  rw [he]
  have hsub : m - 3 + 1 + 2 = m := by omega
  nlinarith

end OMA.X_mo_324627

open OMA.S_mo_324627 OMA.X_mo_324627 in
theorem OMA.solution : type_of% @OMA.S_mo_324627.main := by
  refine ⟨4, quartic, Or.inr rfl, quartic_homogeneous, irreducible_quartic, ?_⟩
  rw [singular_eq]
  exact ⟨curve_prime, hessian_rank, 6, 4, 3, by decide, by decide, fun _ h => hilbert_curve h⟩
