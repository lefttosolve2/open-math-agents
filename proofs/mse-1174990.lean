import OMAStatements.S_mse_1174990
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1174990.main := by
  intro x y hx hy
  have h1 := Real.sq_sqrt (show 0 ≤ x by linarith)
  have h2 := Real.sq_sqrt (show 0 ≤ y by linarith)
  have e : x - y = (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) := by linear_combination (-1) * h1 + h2
  have hsx : 1 ≤ Real.sqrt x := by nlinarith [Real.sqrt_nonneg x]
  have hsy : 1 ≤ Real.sqrt y := by nlinarith [Real.sqrt_nonneg y]
  have hsum : 2 ≤ Real.sqrt x + Real.sqrt y := by linarith
  rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.sqrt x + Real.sqrt y)]
  nlinarith [mul_nonneg (abs_nonneg (Real.sqrt x - Real.sqrt y)) (sub_nonneg.mpr hsum)]
