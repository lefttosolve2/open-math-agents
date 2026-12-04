import OMAStatements.S_mo_115992
import Mathlib

-- The integral is computed by the interval-integral simp set; the bound is
-- (x - 1/2)^2 >= 0 together with x(1-x) >= 0 on the unit interval.

theorem OMA.solution : type_of% @OMA.S_mo_115992.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have h1 : (∫ t in (0:ℝ)..x, (2 * t - 1)) =
        (∫ t in (0:ℝ)..x, 2 * t) - ∫ t in (0:ℝ)..x, (1 : ℝ) := by
      apply intervalIntegral.integral_sub
      · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
      · exact continuous_const.intervalIntegrable _ _
    rw [h1, intervalIntegral.integral_const_mul, integral_id]
    simp
    ring
  · intro x h0 h1
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x - 1 / 2)]
  · norm_num [abs_of_neg]
