import OMAStatements.S_mo_115992
import Mathlib

/-!
# The integral of `2t - 1` and the bound `|x^2 - x| ≤ 1/4` on `[0, 1]`

The integral is computed termwise. For the bound, `x^2 - x + 1/4 = (x - 1/2)^2 ≥ 0` and
`x (1 - x) ≥ 0` on `[0, 1]`; equality holds at `x = 1/2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_115992.main := by
  refine ⟨fun x => ?_, fun x h0 h1 => ?_, ?_⟩
  · rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const]
    · first
        | (simp; ring)
        | simp
    · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
    · exact continuous_const.intervalIntegrable _ _
  · rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (x - 1 / 2)]
    · nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  · rw [show ((1 : ℝ) / 2) ^ 2 - 1 / 2 = -(1 / 4) by norm_num, abs_neg,
      abs_of_pos (by norm_num)]
