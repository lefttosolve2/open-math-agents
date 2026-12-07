import OMAStatements.S_mse_3305557
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3305557.main := by
  intro x hx
  have hd : 0 ≤ x ^ 2 - 4 := by nlinarith
  have hs2 : Real.sqrt (x ^ 2 - 4) ^ 2 = x ^ 2 - 4 := Real.sq_sqrt hd
  refine ⟨(x + Real.sqrt (x ^ 2 - 4)) / 2, ?_⟩
  have hm : (x + Real.sqrt (x ^ 2 - 4)) / 2 * (x - (x + Real.sqrt (x ^ 2 - 4)) / 2) = 1 := by
    linear_combination (-1 / 4 : ℝ) * hs2
  rw [← eq_one_div_of_mul_eq_one_right hm]
  ring
