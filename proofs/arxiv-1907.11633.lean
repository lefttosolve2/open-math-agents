import OMAStatements.S_arxiv_1907_11633
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_11633.main := by
  intro ε x hε hx
  congr 1
  have hS : {y : ℝ | |x| > ε * y} = Set.Iio (|x| / ε) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_Iio, gt_iff_lt]
    rw [lt_div_iff₀ hε, mul_comm]
  have hc : 0 ≤ |x| / ε := by positivity
  have hc2 : (|x| / ε) ^ 2 = x ^ 2 / ε ^ 2 := by rw [div_pow, sq_abs]
  have hF : ∫ y in (0 : ℝ)..(|x| / ε), (1 / x) * (2 * y / (1 + y ^ 2) ^ 2) =
      -(1 / x) * (1 + (|x| / ε) ^ 2)⁻¹ - (-(1 / x) * (1 + (0 : ℝ) ^ 2)⁻¹) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y => -(1 / x) * (1 + y ^ 2)⁻¹) ?_ ?_
    · intro y _
      have h1 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * y) y := by
        simpa using (hasDerivAt_pow 2 y).const_add 1
      have hpos : (1 : ℝ) + y ^ 2 ≠ 0 := by positivity
      have h2 : HasDerivAt (fun y : ℝ => -(1 / x) * (1 + y ^ 2)⁻¹)
          (-(1 / x) * (-(2 * y) / (1 + y ^ 2) ^ 2)) y := (h1.inv hpos).const_mul (-(1 / x))
      have e : -(1 / x) * (-(2 * y) / (1 + y ^ 2) ^ 2) = 1 / x * (2 * y / (1 + y ^ 2) ^ 2) := by
        ring
      rw [e] at h2
      exact h2
    · apply Continuous.intervalIntegrable
      exact continuous_const.mul ((continuous_const.mul continuous_id).div
        ((continuous_const.add (continuous_id.pow 2)).pow 2) (fun y => by positivity))
  rw [hS, MeasureTheory.setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hc, hF, hc2]
  have hε' : ε ≠ 0 := hε.ne'
  have h3 : ε ^ 2 + x ^ 2 ≠ 0 := by positivity
  field_simp
  ring
