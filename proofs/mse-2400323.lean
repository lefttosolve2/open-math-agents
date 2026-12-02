import OMAStatements.S_mse_2400323
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2400323.main := by
  refine ⟨fun y => (Real.exp y - Real.exp (-y)) / 2, fun x => ?_⟩
  have hs : (0 : ℝ) ≤ x ^ 2 + 1 := by positivity
  have hsq := Real.sq_sqrt hs
  have hlt : |x| < Real.sqrt (x ^ 2 + 1) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hpos : 0 < x + Real.sqrt (x ^ 2 + 1) := by linarith [neg_abs_le x]
  show (Real.exp (Real.log (x + Real.sqrt (x ^ 2 + 1))) - Real.exp (-Real.log (x + Real.sqrt (x ^ 2 + 1)))) / 2 = x
  rw [Real.exp_neg, Real.exp_log hpos]
  field_simp
  nlinarith [hsq]
