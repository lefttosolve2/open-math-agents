import OMAStatements.S_mse_4423579
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4423579.main := by
  intro x y
  set s := Real.sqrt (1 + y ^ 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : |y| ≤ s := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (x - y))
  have h3 : y * (x - y) ≤ |y| * |x - y| := by
    rw [← abs_mul]
    exact le_abs_self _
  have h4 : (x - y) ^ 2 = |x - y| ^ 2 := (sq_abs _).symm
  have key : 1 + x ^ 2 ≤ (s + |x - y|) ^ 2 := by nlinarith
  calc Real.sqrt (1 + x ^ 2) ≤ Real.sqrt ((s + |x - y|) ^ 2) := Real.sqrt_le_sqrt key
    _ = s + |x - y| := Real.sqrt_sq (by positivity)
