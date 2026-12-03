import OMAStatements.S_arxiv_1907_11633

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_1907_11633.main := by
  intro ε x hε hx
  congr 1
  have hS : {y : ℝ | |x| > ε * y} = Set.Iio (|x| / ε) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_Iio, gt_iff_lt]
    rw [lt_div_iff₀ hε, mul_comm]
  rw [hS, MeasureTheory.integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, Set.Iio_inter_Ioi]
  have hY : 0 < |x| / ε := div_pos (abs_pos.2 hx) hε
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hY.le]
  have hd : ∀ y ∈ uIcc 0 (|x| / ε), HasDerivAt (fun y : ℝ => -(1 / x) * (1 + y ^ 2)⁻¹)
      ((1 / x) * (2 * y / (1 + y ^ 2) ^ 2)) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add 1
    have h2 := (h1.inv (by positivity)).const_mul (-(1 / x))
    exact h2.congr_deriv (by ring)
  have hc : Continuous (fun y : ℝ => (1 / x) * (2 * y / (1 + y ^ 2) ^ 2)) :=
    continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) (fun y => by positivity))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  have hsq : (|x| / ε) ^ 2 = x ^ 2 / ε ^ 2 := by rw [div_pow, sq_abs]
  rw [hsq]
  field_simp
  ring
