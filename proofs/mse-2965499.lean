import OMAStatements.S_mse_2965499
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2965499.main := by
  obtain ⟨c, -, hc⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    (f := fun x : ℝ => 4 * x ^ 3 + 4 * x - 6) (by fun_prop)
    (show (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => 4 * x ^ 3 + 4 * x - 6) 0) ((fun x : ℝ => 4 * x ^ 3 + 4 * x - 6) 1) by norm_num)
  have hc' : 4 * c ^ 3 + 4 * c - 6 = 0 := hc
  refine ⟨c, hc', fun y hy => ?_⟩
  have key : (y - c) * (4 * (y ^ 2 + y * c + c ^ 2) + 4) = 0 := by linear_combination hy - hc'
  have hpos : 0 < 4 * (y ^ 2 + y * c + c ^ 2) + 4 := by
    nlinarith [sq_nonneg (y + c), sq_nonneg y, sq_nonneg c]
  rcases mul_eq_zero.mp key with h | h
  · linarith
  · linarith
