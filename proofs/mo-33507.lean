import OMAStatements.S_mo_33507

namespace CountableDenominators

open OMA.S_mo_33507 MvPolynomial Set Metric

def quartic {R : Type*} [Ring R] (x y z w : R) : R :=
  x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 + w ^ 4 - 4 * x * y * z * w

theorem map_quartic {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (x y z w : R) :
    f (quartic x y z w) = quartic (f x) (f y) (f z) (f w) := by
  simp only [quartic, map_sub, map_add, map_mul, map_pow, map_ofNat]

theorem quartic_homogeneous {n : ℕ} {x y z w : Forms n} (hx : x.IsHomogeneous 1)
    (hy : y.IsHomogeneous 1) (hz : z.IsHomogeneous 1) (hw : w.IsHomogeneous 1) :
    (quartic x y z w).IsHomogeneous 4 := by
  have hxy : (x ^ 2 * y ^ 2).IsHomogeneous 4 := (hx.pow 2).mul (hy.pow 2)
  have hyz : (y ^ 2 * z ^ 2).IsHomogeneous 4 := (hy.pow 2).mul (hz.pow 2)
  have hzx : (z ^ 2 * x ^ 2).IsHomogeneous 4 := (hz.pow 2).mul (hx.pow 2)
  have hxyzw : (4 * x * y * z * w).IsHomogeneous 4 := by
    have hfour : (4 : Forms n).IsHomogeneous 0 := by
      rw [← map_ofNat (C : ℝ →+* Forms n) 4]
      exact isHomogeneous_C (Fin n) _
    exact ((((hfour.mul hx).mul hy).mul hz).mul hw)
  exact (((hxy.add hyz).add hzx).add (hw.pow 4)).sub hxyzw

theorem four_product_le_sum {a b c d e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : e ^ 4 = a * b * c * d) : 4 * e ≤ a + b + c + d := by
  by_cases he : e ≤ 0
  · linarith
  have hab : 4 * (a * b) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hcd : 4 * (c * d) ≤ (c + d) ^ 2 := by nlinarith [sq_nonneg (c - d)]
  have hprod := mul_le_mul hab hcd (by positivity : 0 ≤ 4 * (c * d))
    (sq_nonneg (a + b))
  have hs : 0 ≤ (a + b) * (c + d) := by positivity
  have htotal : 4 * ((a + b) * (c + d)) ≤ (a + b + c + d) ^ 2 := by
    nlinarith [sq_nonneg (a + b - (c + d))]
  have htotal2 := pow_le_pow_left₀ (show 0 ≤ 4 * ((a + b) * (c + d)) by positivity) htotal 2
  have hscale := mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ 16 by norm_num)
  have hscaled : 256 * (a * b * c * d) ≤ (4 * ((a + b) * (c + d))) ^ 2 := by
    linear_combination hscale
  apply (pow_le_pow_iff_left₀ (by linarith : 0 ≤ 4 * e) (by positivity)
    (by decide : (4 : ℕ) ≠ 0)).mp
  calc
    (4 * e) ^ 4 = 256 * (a * b * c * d) := by linear_combination 256 * h
    _ ≤ (4 * ((a + b) * (c + d))) ^ 2 := hscaled
    _ ≤ (a + b + c + d) ^ 4 := by simpa only [← pow_mul] using htotal2

theorem quartic_nonneg (x y z w : ℝ) : 0 ≤ quartic x y z w := by
  have h := four_product_le_sum (a := x ^ 2 * y ^ 2) (b := y ^ 2 * z ^ 2)
    (c := z ^ 2 * x ^ 2) (d := w ^ 4) (e := x * y * z * w)
    (by positivity) (by positivity) (by positivity) (by positivity) (by ring)
  unfold quartic
  linarith

noncomputable def fixedQuartic : Forms 4 := quartic (X 0) (X 1) (X 2) (X 3)

noncomputable def testSigns (j i : Fin 4) : ℝ :=
  if j.val ≠ 0 ∧ i.val ≠ 0 ∧ i.val ≠ j.val then -1 else 1

noncomputable def axis (i j : Fin 4) : ℝ := if j.val = i.val then 1 else 0

set_option maxHeartbeats 1000000 in
theorem sign_average (p : Forms 4) (hp : p.IsHomogeneous 2) :
    (∑ j : Fin 4, eval (testSigns j) p) = 4 * ∑ i : Fin 4, eval (axis i) p := by
  rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := p.support),
    Finset.sum_comm (s := Finset.univ) (t := p.support)]
  apply Finset.sum_congr rfl
  intro m hm
  have hd := hp.degree_eq_sum_deg_support hm
  change 2 = m.degree at hd
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_four] at hd
  simp only [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_four, Fin.sum_univ_four, testSigns, axis]
  have h0 : m 0 ≤ 2 := by omega
  have h1 : m 1 ≤ 2 := by omega
  have h2 : m 2 ≤ 2 := by omega
  have h3 : m 3 ≤ 2 := by omega
  interval_cases d0 : m 0 <;> interval_cases d1 : m 1 <;>
    interval_cases d2 : m 2 <;> interval_cases d3 : m 3 <;>
    try omega
  all_goals norm_num [d0, d1, d2, d3] <;> ring

theorem each_sq_zero {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf : (∑ i, f i ^ 2) = 0) (i : ι) : f i = 0 := by
  have hi := Finset.single_le_sum (f := fun i => f i ^ 2) (fun i _ => sq_nonneg (f i))
    (Finset.mem_univ i)
  rw [hf] at hi
  nlinarith [sq_nonneg (f i)]

theorem not_quadratic_squares {m : ℕ} (g : Fin m → Forms 4)
    (hg : ∀ i, (g i).IsHomogeneous 2) (he : ∑ i, g i ^ 2 = fixedQuartic) : False := by
  have eval_at (x : Fin 4 → ℝ) : ∑ i, (eval x (g i)) ^ 2 =
      quartic (x 0) (x 1) (x 2) (x 3) := by
    have h := congrArg (eval x) he
    simpa only [map_sum, map_pow, fixedQuartic, map_quartic, eval_X] using h
  have hs (j : Fin 4) : quartic (testSigns j 0) (testSigns j 1) (testSigns j 2)
      (testSigns j 3) = 0 := by
    fin_cases j <;> norm_num [testSigns, quartic]
  have hz (j : Fin 4) (hj : j ≠ 3) :
      quartic (axis j 0) (axis j 1) (axis j 2) (axis j 3) = 0 := by
    fin_cases j <;> first | contradiction | norm_num [axis, quartic]
  have hw : quartic (axis 3 0) (axis 3 1) (axis 3 2) (axis 3 3) = 1 := by
    norm_num [axis, quartic, Fin.ext_iff]
  have hv (i : Fin m) : eval (axis 3) (g i) = 0 := by
    have ht (j : Fin 4) := each_sq_zero ((eval_at (testSigns j)).trans (hs j)) i
    have he' (j : Fin 4) (hj : j ≠ 3) := each_sq_zero ((eval_at (axis j)).trans (hz j hj)) i
    have h := sign_average (g i) (hg i)
    rw [Finset.sum_eq_zero (fun j _ => ht j), Fin.sum_univ_four,
      he' 0 (by decide), he' 1 (by decide), he' 2 (by decide)] at h
    linarith
  have h := (eval_at (axis 3)).trans hw
  rw [Finset.sum_eq_zero (fun i _ => by rw [hv i, zero_pow (by decide)])] at h
  norm_num at h

theorem continuous_eval_form {n : ℕ} (p : Forms n) :
    Continuous (fun x : Fin n → ℝ => eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using (continuous_const : Continuous (fun _ : Fin n → ℝ => a))
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p i hp => simpa only [map_mul, eval_X] using hp.fun_mul (continuous_apply i)

theorem dense_nonvanishing {n : ℕ} {p : Forms n} (hp : p ≠ 0) :
    Dense {x : Fin n → ℝ | eval x p ≠ 0} := by
  rw [dense_iff_inter_open]
  intro U hU hne
  by_contra he
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  apply hp
  apply MvPolynomial.funext_set (fun i => Ioo (x i - r) (x i + r))
    (fun i => Set.Ioo_infinite (by linarith))
  intro y hy
  have hdist : dist y x < r := by
    rw [dist_eq_norm, pi_norm_lt_iff hr]
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt]
    have hi := hy i (mem_univ i)
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  rw [map_zero]
  by_contra hq
  exact he ⟨y, hball hdist, hq⟩

theorem choose_point (q : ℕ → Forms 5) (hq : ∀ i, q i ≠ 0) :
    ∃ x : Fin 5 → ℝ, x 0 ≠ 0 ∧ ∀ i, eval x (q i) ≠ 0 := by
  let p : Option ℕ → Forms 5 := fun i => i.elim (X 0) q
  let U (i : Option ℕ) := {x : Fin 5 → ℝ | eval x (p i) ≠ 0}
  have ho (i : Option ℕ) : IsOpen (U i) :=
    isOpen_ne_fun (continuous_eval_form (p i)) continuous_const
  have hd (i : Option ℕ) : Dense (U i) := by
    apply dense_nonvanishing
    cases i with
    | none => exact X_ne_zero 0
    | some i => exact hq i
  obtain ⟨x, hx⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  have h (i : Option ℕ) : eval x (p i) ≠ 0 := mem_iInter.mp hx i
  exact ⟨x, by simpa [p] using h none, fun i => h (some i)⟩

end CountableDenominators

namespace CountableDenominators

open OMA.S_mo_33507 MvPolynomial

noncomputable def centeredCoord (v : Fin 5 → ℝ) (i : Fin 4) : Forms 5 :=
  X i.succ - C (v i.succ / v 0) * X 0

noncomputable def centeredQuartic (v : Fin 5 → ℝ) : Forms 5 :=
  quartic (centeredCoord v 0) (centeredCoord v 1) (centeredCoord v 2) (centeredCoord v 3)

theorem centered_homogeneous (v : Fin 5 → ℝ) : (centeredQuartic v).IsHomogeneous 4 := by
  have hc (i : Fin 4) : (centeredCoord v i).IsHomogeneous 1 :=
    (isHomogeneous_X _ _).sub ((isHomogeneous_X _ _).C_mul _)
  exact quartic_homogeneous (hc 0) (hc 1) (hc 2) (hc 3)

theorem centered_nonneg (v x : Fin 5 → ℝ) : 0 ≤ eval x (centeredQuartic v) := by
  rw [centeredQuartic, map_quartic]
  exact quartic_nonneg _ _ _ _

abbrev LinePolys := Polynomial (Forms 4)

noncomputable def direction : Fin 5 → Forms 4 := Fin.cases 0 X

noncomputable def substitute (v : Fin 5 → ℝ) : Forms 5 →+* LinePolys :=
  eval₂Hom (Polynomial.C.comp C)
    (fun i => Polynomial.C (C (v i)) + Polynomial.C (direction i) * Polynomial.X)

theorem substitute_C (v : Fin 5 → ℝ) (a : ℝ) :
    substitute v (C a) = Polynomial.C (C a) :=
  eval₂Hom_C _ _ _

theorem substitute_X (v : Fin 5 → ℝ) (i : Fin 5) :
    substitute v (X i) =
      Polynomial.C (C (v i)) + Polynomial.C (direction i) * Polynomial.X :=
  eval₂Hom_X' _ _ _

theorem constant_substitute (v : Fin 5 → ℝ) (p : Forms 5) :
    (substitute v p).eval 0 = C (eval v p) := by
  have h : (Polynomial.evalRingHom (0 : Forms 4)).comp (substitute v) = C.comp (eval v) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [substitute_C]
    · intro i
      simp [substitute_X]
  exact DFunLike.congr_fun h p

theorem substitute_centered (v : Fin 5 → ℝ) (hv : v 0 ≠ 0) (i : Fin 4) :
    substitute v (centeredCoord v i) = Polynomial.X * Polynomial.C (X i) := by
  rw [centeredCoord, map_sub, map_mul, substitute_X, substitute_C, substitute_X]
  simp only [direction, Fin.cases_zero, Fin.cases_succ, map_zero, zero_mul, add_zero,
    ← map_mul, div_mul_cancel₀ _ hv]
  ring

theorem substitute_quartic (v : Fin 5 → ℝ) (hv : v 0 ≠ 0) :
    substitute v (centeredQuartic v) = Polynomial.X ^ 4 * Polynomial.C fixedQuartic := by
  unfold centeredQuartic fixedQuartic
  rw [map_quartic, map_quartic]
  simp only [substitute_centered v hv, quartic]
  ring

theorem direction_degree (i : Fin 5) : (direction i).IsHomogeneous 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact isHomogeneous_zero _ _ _
  · exact isHomogeneous_X _ _

theorem coeff_substitute_homogeneous (v : Fin 5 → ℝ) (p : Forms 5) :
    ∀ n : ℕ, ((substitute v p).coeff n).IsHomogeneous n := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    intro n
    rw [substitute_C, Polynomial.coeff_C]
    cases n with
    | zero => exact isHomogeneous_C _ _
    | succ n => simp [isHomogeneous_zero]
  | add p q hp hq =>
    intro n
    rw [map_add, Polynomial.coeff_add]
    exact (hp n).add (hq n)
  | mul_X p i hp =>
    intro n
    rw [map_mul, substitute_X, mul_add, ← mul_assoc, Polynomial.coeff_add, Polynomial.coeff_mul_C]
    have hh : ((substitute v p).coeff n * C (v i)).IsHomogeneous n := by
      simpa only [Nat.add_zero] using (hp n).mul (isHomogeneous_C _ _)
    cases n with
    | zero =>
      simpa only [Polynomial.coeff_mul_X_zero, add_zero] using hh
    | succ n =>
      rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
      exact hh.add ((hp n).mul (direction_degree i))

theorem each_poly_square_zero {m : ℕ} {g : Fin m → Forms 4}
    (hg : ∑ i, g i ^ 2 = 0) (i : Fin m) : g i = 0 := by
  apply MvPolynomial.funext
  intro x
  have h := congrArg (eval x) hg
  simp only [map_sum, map_pow, map_zero] at h
  simpa only [map_zero] using each_sq_zero h i

theorem strip_X {m : ℕ} {g : Fin m → LinePolys} {p : LinePolys}
    (hg : ∑ i, g i ^ 2 = Polynomial.X ^ 2 * p) :
    ∃ h : Fin m → LinePolys, (∀ i, g i = Polynomial.X * h i) ∧ ∑ i, h i ^ 2 = p := by
  have h := congrArg (Polynomial.evalRingHom (0 : Forms 4)) hg
  simp only [map_sum, map_pow, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_X,
    zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] at h
  have hdiv (i : Fin m) : Polynomial.X ∣ g i := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    exact each_poly_square_zero h i
  choose h' hh' using hdiv
  refine ⟨h', hh', ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 Polynomial.X_ne_zero)
  rw [Finset.mul_sum]
  simpa only [hh', mul_pow] using hg

theorem not_after_multiplying {v : Fin 5 → ℝ} (hv : v 0 ≠ 0) {q : Forms 5}
    (hq : eval v q ≠ 0) : ¬ IsSumOfSquares (q ^ 2 * centeredQuartic v) := by
  rintro ⟨m, g, hg⟩
  let Q := substitute v q
  have h : ∑ i, (substitute v (g i)) ^ 2 =
      Polynomial.X ^ 2 * (Polynomial.X ^ 2 * (Q ^ 2 * Polynomial.C fixedQuartic)) := by
    calc
      _ = Q ^ 2 * substitute v (centeredQuartic v) := by
        simpa only [Q, map_sum, map_mul, map_pow] using (congrArg (substitute v) hg).symm
      _ = _ := by rw [substitute_quartic v hv]; ring
  obtain ⟨g1, h1, hsq1⟩ := strip_X h
  obtain ⟨g2, h2, hsq2⟩ := strip_X hsq1
  have hcoef (i : Fin m) : (g2 i).eval 0 = (substitute v (g i)).coeff 2 := by
    have he : substitute v (g i) = Polynomial.X ^ 2 * g2 i := by
      rw [h1 i, h2 i, pow_two, mul_assoc]
    rw [he, ← Polynomial.coeff_zero_eq_eval_zero]
    exact (Polynomial.coeff_X_pow_mul (g2 i) 2 0).symm
  set a := eval v q with ha
  have hs : ∑ i, ((g2 i).eval 0) ^ 2 = (C a) ^ 2 * fixedQuartic := by
    have hd := congrArg (Polynomial.evalRingHom (0 : Forms 4)) hsq2
    simpa only [Q, ha, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
      constant_substitute, Polynomial.eval_C] using hd
  let g3 (i : Fin m) : Forms 4 := C (a⁻¹) * (g2 i).eval 0
  have h3deg (i : Fin m) : (g3 i).IsHomogeneous 2 := by
    have hi := coeff_substitute_homogeneous v (g i) 2
    rw [← hcoef i] at hi
    exact hi.C_mul _
  have h3 : ∑ i, g3 i ^ 2 = fixedQuartic := by
    simp only [g3, mul_pow, ← Finset.mul_sum, hs]
    rw [← mul_assoc, ← mul_pow, ← map_mul, inv_mul_cancel₀ (show a ≠ 0 from hq),
      map_one, one_pow, one_mul]
  exact not_quadratic_squares g3 h3deg h3

end CountableDenominators

open OMA.S_mo_33507 CountableDenominators in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_33507.main) := by
  intro h
  obtain ⟨q, hq, hcover⟩ := h 5 4 (by decide)
  obtain ⟨v, hv, hvg⟩ := choose_point q (fun i => (hq i).1)
  obtain ⟨i, hi⟩ := hcover (centeredQuartic v) (centered_homogeneous v) (centered_nonneg v)
  exact not_after_multiplying hv (hvg i) hi
