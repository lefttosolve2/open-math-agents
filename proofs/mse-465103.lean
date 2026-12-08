import OMAStatements.S_mse_465103
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_465103.main := by
  have ha : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hb : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hc : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have e : ∀ a b c : ℝ, (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) = 2 * a ^ 2 * b ^ 2 + 2 * a ^ 2 * c ^ 2 + 2 * b ^ 2 * c ^ 2 - (a ^ 2) ^ 2 - (b ^ 2) ^ 2 - (c ^ 2) ^ 2 := by
    intro a b c
    ring
  rw [e, ha, hb, hc]
  norm_num
