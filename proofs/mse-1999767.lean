import OMAStatements.S_mse_1999767
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1999767.main := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs : Real.sqrt 3 < 2 := by nlinarith
  have e1 : 26 + 15 * Real.sqrt 3 = (2 + Real.sqrt 3) ^ 3 := by
    linear_combination (-(Real.sqrt 3 + 6)) * h3
  have e2 : 26 - 15 * Real.sqrt 3 = (2 - Real.sqrt 3) ^ 3 := by
    linear_combination (Real.sqrt 3 - 6) * h3
  have key : ∀ y : ℝ, 0 ≤ y → (y ^ 3) ^ ((1 : ℝ) / 3) = y := by
    intro y hy
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
    norm_num
  rw [e1, e2, key _ (by linarith), key _ (by linarith)]
  ring
