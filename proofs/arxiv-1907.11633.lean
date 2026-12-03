import OMAStatements.S_arxiv_1907_11633

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_11633.main := by
  intro ε x hε hx
  let b := |x| / ε
  have hb : 0 ≤ b := div_nonneg (abs_nonneg _) hε.le
  have hset : {y : ℝ | |x| > ε * y} = Iio b := by
    ext y
    change ε * y < |x| ↔ y < |x| / ε
    rw [lt_div_iff₀ hε, mul_comm]
  let kernel (y : ℝ) := 2 * y / (1 + y ^ 2) ^ 2
  have hcontinuous : Continuous kernel := by
    dsimp only [kernel]
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro y
    positivity
  have hderiv (y : ℝ) : HasDerivAt (fun z : ℝ => 1 - (1 + z ^ 2)⁻¹) (kernel y) y := by
    have hp : HasDerivAt (fun z : ℝ => 1 + z ^ 2) (2 * y) y := by
      simpa using ((hasDerivAt_id' y).fun_pow 2).const_add (1 : ℝ)
    have hi : HasDerivAt (fun z : ℝ => (1 + z ^ 2)⁻¹)
        (-(2 * y) / (1 + y ^ 2) ^ 2) y := hp.fun_inv (by positivity)
    rw [show kernel y = -(-(2 * y) / (1 + y ^ 2) ^ 2) by simp [kernel, neg_div]]
    exact hi.const_sub 1
  have hintegral : (∫ y in (0 : ℝ)..b, kernel y) = 1 - (1 + b ^ 2)⁻¹ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y)
      (hcontinuous.intervalIntegrable _ _)]
    norm_num
  rw [hset, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  rw [inter_comm (Iio b), Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb]
  change _ = _ * (∫ y in (0 : ℝ)..b, (1 / x) * kernel y)
  rw [intervalIntegral.integral_const_mul, hintegral]
  have hden : ε ^ 2 + x ^ 2 ≠ 0 := by positivity
  have hdenb : 1 + b ^ 2 ≠ 0 := by positivity
  congr 1
  have hb2 : b ^ 2 = x ^ 2 / ε ^ 2 := by simp [b, div_pow, sq_abs]
  rw [hb2] at hdenb ⊢
  field_simp [hε.ne', hx, hden, hdenb]
  <;> ring
