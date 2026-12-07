import OMAStatements.S_mse_4096519
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4096519.main := by
  rintro ⟨x, y, h⟩
  have hy : y ^ 2 ≤ 2 := by nlinarith [sq_nonneg x]
  have hx : x ^ 2 ≤ 8 := by nlinarith [sq_nonneg y]
  have a : -1 ≤ y := by nlinarith
  have b : y ≤ 1 := by nlinarith
  have c : -2 ≤ x := by nlinarith
  have d : x ≤ 2 := by nlinarith
  interval_cases x <;> interval_cases y <;> norm_num at h
