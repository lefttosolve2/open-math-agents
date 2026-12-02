import OMAStatements.S_mo_485471

open scoped ContDiff
open OMA.S_mo_485471

namespace OMA.Mo485471

/-! The half-plane metric in coordinates `(x,y)` with height `exp (-x)`
is `dx² + exp (2*x) dy²`. -/

private abbrev Point := Fin 2 → ℝ

private noncomputable def weight (p : Point) : ℝ := Real.exp (p 0) ^ 2

private lemma weight_pos (p : Point) : 0 < weight p := by
  unfold weight
  positivity

private noncomputable def hyperbolic : MetricTensor 2 where
  tensor p := Matrix.diagonal ![1, weight p]
  smooth := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, weight] <;> fun_prop
  posDef p := Matrix.PosDef.diagonal (by
    intro i
    fin_cases i
    · simp
    · simpa using weight_pos p)

private lemma partial_const (i : Fin 2) (c : ℝ) (p : Point) :
    partialDeriv i (fun _ => c) p = 0 := by
  simp [partialDeriv]

private lemma partial_weight (i : Fin 2) (p : Point) :
    partialDeriv i weight p = 2 * weight p * (Pi.single i 1 : Point) 0 := by
  unfold partialDeriv weight
  rw [((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) p).exp.pow 2).fderiv]
  simp
  ring

private lemma partial_neg_weight (i : Fin 2) (p : Point) :
    partialDeriv i (fun q => -weight q) p = -(2 * weight p * (Pi.single i 1 : Point) 0) := by
  rw [← partial_weight]
  simp [partialDeriv, fderiv_fun_neg]

private lemma tensor_inv (p : Point) :
    (hyperbolic.tensor p)⁻¹ = Matrix.diagonal ![1, (weight p)⁻¹] := by
  apply Matrix.inv_eq_left_inv
  change Matrix.diagonal ![1, (weight p)⁻¹] * Matrix.diagonal ![1, weight p] = 1
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp [(weight_pos p).ne']

private lemma connection (p : Point) (a i j : Fin 2) :
    christoffel hyperbolic p a i j =
      ![![![0, 0], ![0, -weight p]], ![![0, 1], ![1, 0]]] a i j := by
  unfold christoffel
  simp only [tensor_inv]
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [hyperbolic, Fin.sum_univ_two, partial_const, partial_weight, Pi.single_apply] <;>
    field_simp [(weight_pos p).ne']

private lemma sectional (p u v : Point) :
    sectionalNumerator hyperbolic p u v = -weight p * (u 0 * v 1 - u 1 * v 0) ^ 2 := by
  simp only [sectionalNumerator, curvature, Fin.sum_univ_two, connection]
  simp [hyperbolic, partial_const, partial_neg_weight]
  ring

private lemma geodesic_equations (γ : ℝ → Point) :
    IsGeodesic hyperbolic γ ↔ ContDiff ℝ ∞ γ ∧ ∀ t,
      deriv (deriv γ) t 0 = weight (γ t) * (deriv γ t 1) ^ 2 ∧
      deriv (deriv γ) t 1 = -2 * deriv γ t 0 * deriv γ t 1 := by
  have eq (t : ℝ) (a : Fin 2) :
      (-∑ i, ∑ j, christoffel hyperbolic (γ t) a i j * deriv γ t i * deriv γ t j) =
        ![weight (γ t) * (deriv γ t 1) ^ 2, -2 * deriv γ t 0 * deriv γ t 1] a := by
    fin_cases a <;> simp [Fin.sum_univ_two, connection] <;> ring
  simp only [IsGeodesic, eq, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma hasDerivAt_pair {f g : ℝ → ℝ} {a b t : ℝ}
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) :
    HasDerivAt (fun s => ![f s, g s]) ![a, b] t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hf
  · exact hg

private lemma contDiff_pair {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun t => ![f t, g t]) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact hf
  · exact hg

private noncomputable def vertical (p : Point) (a : ℝ) (t : ℝ) : Point :=
  ![p 0 + a * t, p 1]

private lemma vertical_deriv (p : Point) (a : ℝ) :
    deriv (vertical p a) = fun _ => ![a, 0] := by
  funext t
  exact (hasDerivAt_pair ((hasDerivAt_const_mul (x := t) a).const_add (p 0))
    (hasDerivAt_const t (p 1))).deriv

private lemma vertical_geodesic (p : Point) (a : ℝ) : IsGeodesic hyperbolic (vertical p a) := by
  apply (geodesic_equations _).mpr
  rw [vertical_deriv]
  exact ⟨contDiff_pair (by fun_prop) contDiff_const, fun t => by simp⟩

/-! For unit coefficients `a² + exp (2*p₀) b² = 1`, the following
curves have constant speed `|r|` and initial velocity `(r*a,r*b)`. -/

private noncomputable def denom (r a t : ℝ) : ℝ :=
  Real.cosh (r * t) + a * Real.sinh (r * t)

private noncomputable def slope (r a t : ℝ) : ℝ :=
  Real.sinh (r * t) + a * Real.cosh (r * t)

private lemma coeff_bound {p : Point} {a b : ℝ} (h : a ^ 2 + weight p * b ^ 2 = 1) :
    |a| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  linarith [mul_nonneg (weight_pos p).le (sq_nonneg b)]

private lemma denom_pos {a : ℝ} (ha : |a| ≤ 1) (r t : ℝ) : 0 < denom r a t := by
  have hs : |Real.sinh (r * t)| < Real.cosh (r * t) := by
    rw [abs_lt]
    refine ⟨?_, Real.sinh_lt_cosh _⟩
    simpa only [Real.sinh_neg, Real.cosh_neg, neg_neg] using
      neg_lt_neg (Real.sinh_lt_cosh (-(r * t)))
  have hab : |a * Real.sinh (r * t)| ≤ |Real.sinh (r * t)| := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ha (abs_nonneg (Real.sinh (r * t)))
  have hneg := neg_abs_le (a * Real.sinh (r * t))
  unfold denom
  linarith

private lemma hasDerivAt_denom (r a t : ℝ) :
    HasDerivAt (denom r a) (r * slope r a t) t := by
  have ht := hasDerivAt_const_mul (x := t) r
  rw [show r * slope r a t =
      Real.sinh (r * t) * r + a * (Real.cosh (r * t) * r) by unfold slope; ring]
  exact ht.cosh.fun_add (ht.sinh.const_mul a)

private lemma hasDerivAt_slope (r a t : ℝ) :
    HasDerivAt (slope r a) (r * denom r a t) t := by
  have ht := hasDerivAt_const_mul (x := t) r
  rw [show r * denom r a t =
      Real.cosh (r * t) * r + a * (Real.sinh (r * t) * r) by unfold denom; ring]
  exact ht.sinh.fun_add (ht.cosh.const_mul a)

private noncomputable def curve (p : Point) (r a b t : ℝ) : Point :=
  ![p 0 + Real.log (denom r a t), p 1 + b * Real.sinh (r * t) / denom r a t]

private noncomputable def velocity (r a b t : ℝ) : Point :=
  ![r * slope r a t / denom r a t, b * r / denom r a t ^ 2]

private lemma curve_hasDerivAt (p : Point) (r a b t : ℝ) (ha : |a| ≤ 1) :
    HasDerivAt (curve p r a b) (velocity r a b t) t := by
  have hd := hasDerivAt_denom r a t
  have hne := (denom_pos ha r t).ne'
  have ht := hasDerivAt_const_mul (x := t) r
  unfold curve velocity
  apply hasDerivAt_pair
  · exact (hd.log hne).const_add (p 0)
  · have hnum :
        b * (Real.cosh (r * t) * r) * denom r a t -
          b * Real.sinh (r * t) * (r * slope r a t) = b * r := by
      unfold denom slope
      linear_combination (b * r) * Real.cosh_sq_sub_sinh_sq (r * t)
    simpa only [hnum] using ((ht.sinh.const_mul b).fun_div hd hne).const_add (p 1)

private lemma velocity_hasDerivAt (r a b t : ℝ) (ha : |a| ≤ 1) :
    HasDerivAt (velocity r a b)
      ![r ^ 2 * (1 - a ^ 2) / denom r a t ^ 2,
        -2 * (r * slope r a t / denom r a t) * (b * r / denom r a t ^ 2)] t := by
  have hd := hasDerivAt_denom r a t
  have hk := hasDerivAt_slope r a t
  have hne := (denom_pos ha r t).ne'
  unfold velocity
  apply hasDerivAt_pair
  · have hnum :
        r * (r * denom r a t) * denom r a t - r * slope r a t * (r * slope r a t) =
          r ^ 2 * (1 - a ^ 2) := by
      unfold denom slope
      linear_combination (r ^ 2 * (1 - a ^ 2)) * Real.cosh_sq_sub_sinh_sq (r * t)
    simpa only [hnum] using (hk.const_mul r).fun_div hd hne
  · have hpow : HasDerivAt (fun s => denom r a s ^ 2)
        (2 * denom r a t * (r * slope r a t)) t := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hd.fun_pow 2
    rw [show -2 * (r * slope r a t / denom r a t) * (b * r / denom r a t ^ 2) =
      (0 * denom r a t ^ 2 - b * r * (2 * denom r a t * (r * slope r a t))) /
        (denom r a t ^ 2) ^ 2 by field_simp [hne]; ring]
    exact (hasDerivAt_const t (b * r)).fun_div hpow (pow_ne_zero 2 hne)

private lemma curve_geodesic (p : Point) (r a b : ℝ)
    (hunit : a ^ 2 + weight p * b ^ 2 = 1) : IsGeodesic hyperbolic (curve p r a b) := by
  have ha := coeff_bound hunit
  apply (geodesic_equations _).mpr
  constructor
  · have hd : ContDiff ℝ ∞ (denom r a) := by unfold denom; fun_prop
    have hne : ∀ t, denom r a t ≠ 0 := fun t => (denom_pos ha r t).ne'
    apply contDiff_pair
    · exact contDiff_const.add (hd.log hne)
    · exact contDiff_const.add ((by fun_prop : ContDiff ℝ ∞ (fun t => b * Real.sinh (r * t))).div hd hne)
  · intro t
    have hderiv : deriv (curve p r a b) = velocity r a b :=
      funext fun t => (curve_hasDerivAt p r a b t ha).deriv
    rw [hderiv, (velocity_hasDerivAt r a b t ha).deriv]
    constructor
    · have hp : weight (curve p r a b t) = weight p * denom r a t ^ 2 := by
        simp [weight, curve, Real.exp_add, Real.exp_log (denom_pos ha r t), mul_pow]
      simp only [Matrix.cons_val_zero, hp, velocity, Matrix.cons_val_one]
      rw [show 1 - a ^ 2 = weight p * b ^ 2 by linarith]
      field_simp [(denom_pos ha r t).ne']
    · rfl

private lemma curve_zero (p : Point) (r a b : ℝ) : curve p r a b 0 = p := by
  funext i
  fin_cases i <;> simp [curve, denom]

private lemma curve_deriv_zero (p : Point) (r a b : ℝ) (ha : |a| ≤ 1) :
    deriv (curve p r a b) 0 = ![r * a, r * b] := by
  rw [(curve_hasDerivAt p r a b 0 ha).deriv]
  simp [velocity, denom, slope, mul_comm]

private lemma hyperbolic_complete (p w : Point) :
    ∃ γ : ℝ → Point, IsGeodesic hyperbolic γ ∧ γ 0 = p ∧ deriv γ 0 = w := by
  by_cases hw : w 1 = 0
  · refine ⟨vertical p (w 0), vertical_geodesic p (w 0), ?_, ?_⟩
    · funext i
      fin_cases i <;> simp [vertical]
    · rw [vertical_deriv]
      funext i
      fin_cases i <;> simp [hw]
  · let r := Real.sqrt (w 0 ^ 2 + weight p * w 1 ^ 2)
    have hpos : 0 < w 0 ^ 2 + weight p * w 1 ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (weight_pos p) (sq_pos_of_ne_zero hw))
    have hr : r ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have hrr : r ^ 2 = w 0 ^ 2 + weight p * w 1 ^ 2 := Real.sq_sqrt hpos.le
    let a := w 0 / r
    let b := w 1 / r
    have hunit : a ^ 2 + weight p * b ^ 2 = 1 := by
      dsimp [a, b]
      rw [div_pow, div_pow, ← mul_div_assoc, ← add_div, hrr, div_self (ne_of_gt hpos)]
    refine ⟨curve p r a b, curve_geodesic p r a b hunit, curve_zero p r a b, ?_⟩
    rw [curve_deriv_zero p r a b (coeff_bound hunit)]
    funext i
    fin_cases i
    · change r * (w 0 / r) = w 0
      field_simp [hr]
    · change r * (w 1 / r) = w 1
      field_simp [hr]

private lemma hyperbolic_hadamard : IsHadamard hyperbolic := by
  refine ⟨hyperbolic_complete, fun p u v => ?_⟩
  rw [sectional]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (weight_pos p).le) (sq_nonneg _)

private noncomputable def verticalTransport (a : ℝ) (w : Point) (t : ℝ) : Point :=
  ![w 0, Real.exp (a * (1 - t)) * w 1]

private lemma parallel_vertical (p : Point) (a : ℝ) (w : Point) :
    IsParallelAlong hyperbolic (vertical p a) (verticalTransport a w) := by
  have hd (t : ℝ) : HasDerivAt (verticalTransport a w)
      ![0, Real.exp (a * (1 - t)) * (a * -1) * w 1] t := by
    exact hasDerivAt_pair (hasDerivAt_const t (w 0))
      ((((hasDerivAt_id' t).const_sub 1).const_mul a).exp.mul_const (w 1))
  refine ⟨fun t => (hd t).differentiableAt, fun t i => ?_⟩
  rw [(hd t).deriv, vertical_deriv]
  fin_cases i <;> simp [Fin.sum_univ_two, connection, verticalTransport]
  ring

private lemma verticalTransport_one (a : ℝ) (w : Point) : verticalTransport a w 1 = w := by
  funext i
  fin_cases i <;> simp [verticalTransport]

end OMA.Mo485471

open OMA.Mo485471

/- R W and Willie Wong (MathOverflow 485471) suggest a right isosceles
hyperbolic triangle. The angle at y is strictly less than 45 degrees, as
seen by comparing the two orthonormal components of its outgoing velocity. -/
theorem OMA.solution : type_of% @OMA.S_mo_485471.main := by
  intro h
  let x : Point := ![0, 0]
  let y : Point := ![1, 0]
  let γxy := vertical x 1
  let γxz := curve x 1 0 1
  let z := γxz 1
  have hxzUnit : (0 : ℝ) ^ 2 + weight x * 1 ^ 2 = 1 := by simp [weight, x]
  have hxy0 : γxy 0 = x := by simp [γxy, vertical, x]
  have hxy1 : γxy 1 = y := by simp [γxy, vertical, x, y]
  have hxzVel : deriv γxz 0 = ![0, 1] := by
    simp [γxz, curve_deriv_zero x 1 0 1 (by norm_num)]

  let C := Real.cosh 1
  let S := Real.sinh 1
  let r := Real.arcosh (C ^ 2)
  let u := S / Real.sinh r
  let a := -C * u
  let b := Real.exp (-1) * u
  have hC : 1 < C := Real.one_lt_cosh.mpr one_ne_zero
  have hCne : C ≠ 0 := (Real.cosh_pos 1).ne'
  have hC2 : 1 < C ^ 2 := by nlinarith
  have hr : Real.cosh r = C ^ 2 := Real.cosh_arcosh hC2.le
  have hs : Real.sinh r ≠ 0 := (Real.sinh_pos_iff.mpr (Real.arcosh_pos hC2)).ne'
  have hu : u * Real.sinh r = S := div_mul_cancel₀ _ hs
  have he : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
  have hb : weight y * b ^ 2 = u ^ 2 := by
    change Real.exp 1 ^ 2 * (Real.exp (-1) * u) ^ 2 = u ^ 2
    rw [mul_pow, ← mul_assoc, ← mul_pow, he, one_pow, one_mul]
  have hyzUnit : a ^ 2 + weight y * b ^ 2 = 1 := calc
    _ = (C ^ 2 + 1) * u ^ 2 := by rw [hb]; dsimp [a]; ring
    _ = 1 := by
      dsimp [u]
      rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero 2 hs), one_mul]
      rw [Real.sinh_sq r, hr, show S ^ 2 = C ^ 2 - 1 from Real.sinh_sq 1]
      ring
  let γyz := curve y r a b
  have hD : denom r a 1 = C * Real.exp (-1) := by
    rw [denom, mul_one, hr]
    change C ^ 2 + (-C * u) * Real.sinh r = _
    rw [mul_assoc, hu, ← Real.cosh_sub_sinh 1]
    change C ^ 2 + -C * S = C * (C - S)
    ring
  have hB : b * Real.sinh r = Real.exp (-1) * S := by
    dsimp [b]
    rw [mul_assoc, hu]
  have hyz1 : γyz 1 = z := by
    funext i
    fin_cases i
    · change 1 + Real.log (denom r a 1) = 0 + Real.log (denom 1 0 1)
      rw [hD, Real.log_mul hCne (Real.exp_pos _).ne', Real.log_exp]
      simp [denom, C]
    · change 0 + b * Real.sinh (r * 1) / denom r a 1 =
        0 + 1 * Real.sinh (1 * 1) / denom 1 0 1
      rw [mul_one r, hB, hD]
      simp only [denom, mul_one, zero_mul, add_zero, zero_add, one_mul]
      change Real.exp (-1) * S / (C * Real.exp (-1)) = S / C
      field_simp [(Real.exp_pos (-1)).ne', hCne]

  let V := verticalTransport 1 (deriv γyz 0)
  have hyzVel : deriv γyz 0 = ![r * a, r * b] :=
    curve_deriv_zero y r a b (coeff_bound hyzUnit)
  have hEq := h 2 hyperbolic hyperbolic_hadamard x y z γxy γyz γxz V
    (vertical_geodesic x 1) hxy0 hxy1
    (curve_geodesic y r a b hyzUnit) (curve_zero y r a b) hyz1
    (curve_geodesic x 1 0 1 hxzUnit) (curve_zero x 1 0 1) rfl
    (parallel_vertical x 1 (deriv γyz 0)) (verticalTransport_one 1 (deriv γyz 0))
  have h0 := congrFun hEq (0 : Fin 2)
  have h1 := congrFun hEq (1 : Fin 2)
  simp [V, verticalTransport, hyzVel, γxy, vertical_deriv, hxzVel] at h0 h1
  have hru : r * u = 1 := calc
    r * u = (Real.exp 1 * Real.exp (-1)) * (r * u) := by rw [he, one_mul]
    _ = Real.exp 1 * (r * b) := by dsimp [b]; ring
    _ = 1 := h1
  have hra : r * a = -C := calc
    r * a = -C * (r * u) := by dsimp [a]; ring
    _ = -C := by rw [hru, mul_one]
  rw [hra] at h0
  linarith
