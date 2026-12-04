import OMAStatements.S_mse_3480684
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3480684.main := by
  intro x y hx hy h
  have e : (2 * y - x) ^ 2 = 5 * x ^ 2 := by linear_combination 4 * h
  have hirr : Irrational (Real.sqrt 5) := by
    exact_mod_cast Nat.Prime.irrational_sqrt (p := 5) (by norm_num)
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  have hx0 : (x : ℝ) ≠ 0 := by positivity
  have e' : (2 * (y : ℝ) - x) ^ 2 = 5 * (x : ℝ) ^ 2 := by exact_mod_cast e
  have h5 : (5 : ℝ) = (|2 * (y : ℝ) - x| / x) ^ 2 := by
    rw [div_pow, sq_abs]
    field_simp
    linarith
  apply hirr.ne_rational |2 * y - x| x
  push_cast
  rw [h5, Real.sqrt_sq (by positivity)]
