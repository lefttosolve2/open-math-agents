import OMAStatements.S_mse_1191477
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1191477.main := by
  refine ⟨1, fun x y => ?_⟩
  have hd : 0 ≤ (x ^ 2 + y ^ 2) ^ 2 := by positivity
  rw [abs_div, abs_of_nonneg hd]
  refine div_le_one_of_le₀ ?_ hd
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x ^ 2 - x * y), sq_nonneg (x ^ 2 + x * y), sq_nonneg (x * y), sq_nonneg (y ^ 2)]
