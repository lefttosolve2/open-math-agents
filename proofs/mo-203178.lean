import OMAStatements.S_mo_203178

namespace OMA.X_mo_203178

open OMA.S_mo_203178 MeasureTheory

theorem sq_add_le (A B : ℝ) : (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by
  nlinarith [sq_nonneg (A - B)]

theorem trace_le (a : ℝ) (ha : 1 ≤ a) (u : ℝ → ℝ) (hu : ContDiff ℝ 1 u) :
    ends a (u 0) (u 1) ≤ 5 * bulk a u := by
  have hc : Continuous u := hu.continuous
  have hd : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have hdiff : Differentiable ℝ u := hu.differentiable one_ne_zero
  have hG : ∀ t ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun t => a * ((2 * t - 1) * u t ^ 2))
        (a * (2 * u t ^ 2 + (2 * t - 1) * (2 * u t * deriv u t))) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
    have h2 : HasDerivAt (fun t => u t ^ 2) (2 * u t * deriv u t) t := by
      refine ((hdiff t).hasDerivAt.pow 2).congr_deriv ?_
      simp
    exact (h1.mul h2).const_mul a
  have hint : IntervalIntegrable
      (fun t => a * (2 * u t ^ 2 + (2 * t - 1) * (2 * u t * deriv u t))) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint
  have hint2 : IntervalIntegrable
      (fun t => 5 * ((deriv u t) ^ 2 + (a * u t) ^ 2)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hmono := intervalIntegral.integral_mono_on (zero_le_one' ℝ) hint hint2 (by
    intro t ht
    obtain ⟨h0, h1⟩ := ht
    have e1 : 0 ≤ (1 - (2 * t - 1) ^ 2) * (deriv u t) ^ 2 :=
      mul_nonneg (by nlinarith) (sq_nonneg _)
    have e2 : 0 ≤ (a - 1) * (a * u t ^ 2) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) (sq_nonneg _))
    nlinarith [sq_nonneg (a * u t - (2 * t - 1) * deriv u t), sq_nonneg (a * u t),
      sq_nonneg (deriv u t)])
  rw [hFTC, intervalIntegral.integral_const_mul] at hmono
  unfold ends bulk
  nlinarith [hmono]

theorem ext_le (a : ℝ) (ha : 1 ≤ a) (x y : ℝ) :
    ∃ u : ℝ → ℝ, ContDiff ℝ 1 u ∧ u 0 = x ∧ u 1 = y ∧ bulk a u ≤ 5 * ends a x y := by
  refine ⟨fun t => x * (Real.exp (-a * t) * (1 - t)) + y * (Real.exp (-a * (1 - t)) * t),
    by fun_prop, by simp, by simp, ?_⟩
  have hder : ∀ t : ℝ, HasDerivAt
      (fun t => x * (Real.exp (-a * t) * (1 - t)) + y * (Real.exp (-a * (1 - t)) * t))
      (x * (Real.exp (-a * t) * (-a) * (1 - t) + Real.exp (-a * t) * (-1)) +
        y * (Real.exp (-a * (1 - t)) * a * t + Real.exp (-a * (1 - t)) * 1)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => -a * t) (-a) t := by
      simpa using (hasDerivAt_id t).const_mul (-a)
    have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have h3 : HasDerivAt (fun t : ℝ => -a * (1 - t)) a t := by
      simpa using h2.const_mul (-a)
    exact ((h1.exp.mul h2).const_mul x).add ((h3.exp.mul (hasDerivAt_id t)).const_mul y)
  have hderiv : ∀ t : ℝ, deriv
      (fun t => x * (Real.exp (-a * t) * (1 - t)) + y * (Real.exp (-a * (1 - t)) * t)) t =
      (x * (Real.exp (-a * t) * (-a) * (1 - t) + Real.exp (-a * t) * (-1)) +
        y * (Real.exp (-a * (1 - t)) * a * t + Real.exp (-a * (1 - t)) * 1)) :=
    fun t => (hder t).deriv
  unfold bulk
  simp only [hderiv]
  -- the dominating function and its antiderivative
  have hH : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt
      (fun t => 5 * a * (-(x ^ 2 * Real.exp (-2 * a * t)) + y ^ 2 * Real.exp (-2 * a * (1 - t))))
      (10 * a ^ 2 * (x ^ 2 * Real.exp (-2 * a * t) + y ^ 2 * Real.exp (-2 * a * (1 - t)))) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => -2 * a * t) (-2 * a) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 * a)
    have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have h3 : HasDerivAt (fun t : ℝ => -2 * a * (1 - t)) (2 * a) t := by
      simpa using h2.const_mul (-2 * a)
    have h4 := (((h1.exp.const_mul (x ^ 2)).neg).add (h3.exp.const_mul (y ^ 2))).const_mul (5 * a)
    refine h4.congr_deriv ?_
    ring
  have hint : IntervalIntegrable
      (fun t => 10 * a ^ 2 * (x ^ 2 * Real.exp (-2 * a * t) + y ^ 2 * Real.exp (-2 * a * (1 - t))))
      volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hH hint
  have hint2 : IntervalIntegrable
      (fun t => (x * (Real.exp (-a * t) * (-a) * (1 - t) + Real.exp (-a * t) * (-1)) +
        y * (Real.exp (-a * (1 - t)) * a * t + Real.exp (-a * (1 - t)) * 1)) ^ 2 +
        (a * (x * (Real.exp (-a * t) * (1 - t)) + y * (Real.exp (-a * (1 - t)) * t))) ^ 2)
      volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hmono := intervalIntegral.integral_mono_on (zero_le_one' ℝ) hint2 hint (by
    intro t ht
    obtain ⟨h0, h1⟩ := ht
    have hp : Real.exp (-2 * a * t) = Real.exp (-a * t) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hq : Real.exp (-2 * a * (1 - t)) = Real.exp (-a * (1 - t)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hp, hq]
    have hX : x ^ 2 * Real.exp (-a * t) ^ 2 = (x * Real.exp (-a * t)) ^ 2 := by ring
    have hY : y ^ 2 * Real.exp (-a * (1 - t)) ^ 2 = (y * Real.exp (-a * (1 - t))) ^ 2 := by ring
    rw [hX, hY]
    have e1 : x * (Real.exp (-a * t) * (-a) * (1 - t) + Real.exp (-a * t) * (-1)) =
        -((x * Real.exp (-a * t)) * (a * (1 - t) + 1)) := by ring
    have e2 : y * (Real.exp (-a * (1 - t)) * a * t + Real.exp (-a * (1 - t)) * 1) =
        (y * Real.exp (-a * (1 - t))) * (a * t + 1) := by ring
    have e3 : x * (Real.exp (-a * t) * (1 - t)) = (x * Real.exp (-a * t)) * (1 - t) := by ring
    have e4 : y * (Real.exp (-a * (1 - t)) * t) = (y * Real.exp (-a * (1 - t))) * t := by ring
    rw [e1, e2, e3, e4]
    generalize x * Real.exp (-a * t) = X
    generalize y * Real.exp (-a * (1 - t)) = Y
    have a0 : 0 ≤ a := by linarith
    -- bounds on the two linear factors
    have b1 : (a * (1 - t) + 1) ^ 2 ≤ 4 * a ^ 2 := by
      have : a * (1 - t) + 1 ≤ 2 * a := by nlinarith
      have h' : 0 ≤ a * (1 - t) + 1 := by nlinarith
      nlinarith
    have b2 : (a * t + 1) ^ 2 ≤ 4 * a ^ 2 := by
      have : a * t + 1 ≤ 2 * a := by nlinarith
      have h' : 0 ≤ a * t + 1 := by nlinarith
      nlinarith
    have b3 : (1 - t) ^ 2 ≤ 1 := by nlinarith
    have b4 : t ^ 2 ≤ 1 := by nlinarith
    have c1 : (-(X * (a * (1 - t) + 1)) + Y * (a * t + 1)) ^ 2 ≤
        2 * (X ^ 2 * (a * (1 - t) + 1) ^ 2) + 2 * (Y ^ 2 * (a * t + 1) ^ 2) := by
      calc (-(X * (a * (1 - t) + 1)) + Y * (a * t + 1)) ^ 2
          ≤ 2 * (-(X * (a * (1 - t) + 1))) ^ 2 + 2 * (Y * (a * t + 1)) ^ 2 := sq_add_le _ _
        _ = _ := by ring
    have c2 : (a * (X * (1 - t) + Y * t)) ^ 2 ≤
        2 * a ^ 2 * (X ^ 2 * (1 - t) ^ 2) + 2 * a ^ 2 * (Y ^ 2 * t ^ 2) := by
      calc (a * (X * (1 - t) + Y * t)) ^ 2 = (a * (X * (1 - t)) + a * (Y * t)) ^ 2 := by ring
        _ ≤ 2 * (a * (X * (1 - t))) ^ 2 + 2 * (a * (Y * t)) ^ 2 := sq_add_le _ _
        _ = _ := by ring
    have d1 := mul_le_mul_of_nonneg_left b1 (sq_nonneg X)
    have d2 := mul_le_mul_of_nonneg_left b2 (sq_nonneg Y)
    have d3 := mul_le_mul_of_nonneg_left b3 (mul_nonneg (sq_nonneg a) (sq_nonneg X))
    have d4 := mul_le_mul_of_nonneg_left b4 (mul_nonneg (sq_nonneg a) (sq_nonneg Y))
    linarith)
  rw [hFTC] at hmono
  have hexp : 0 < Real.exp (-2 * a) := Real.exp_pos _
  have a0 : 0 ≤ a := by linarith
  have hval : 5 * a * (-(x ^ 2 * Real.exp (-2 * a * 1)) + y ^ 2 * Real.exp (-2 * a * (1 - 1))) -
      5 * a * (-(x ^ 2 * Real.exp (-2 * a * 0)) + y ^ 2 * Real.exp (-2 * a * (1 - 0))) =
      5 * a * (x ^ 2 + y ^ 2) * (1 - Real.exp (-2 * a)) := by
    simp only [mul_zero, Real.exp_zero, sub_self, sub_zero, mul_one]
    ring
  rw [hval] at hmono
  unfold ends
  have := mul_nonneg (mul_nonneg a0 (add_nonneg (sq_nonneg x) (sq_nonneg y))) hexp.le
  linarith

end OMA.X_mo_203178

open OMA.S_mo_203178 OMA.X_mo_203178 in
theorem OMA.solution : type_of% @OMA.S_mo_203178.main := by
  refine ⟨5, by norm_num, fun n a ha => ⟨fun u hu => ?_, fun x y => ?_⟩⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => trace_le (a j) (ha j) (u j) (hu j)
  · choose u h1 h2 h3 h4 using fun j => ext_le (a j) (ha j) (x j) (y j)
    refine ⟨u, fun j => ⟨h1 j, h2 j, h3 j⟩, ?_⟩
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => h4 j
