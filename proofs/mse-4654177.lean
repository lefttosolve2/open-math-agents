import OMAStatements.S_mse_4654177
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4654177.main := by
  intro x hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    norm_num at hx
  have hx1 : x ≠ 1 := by
    rintro rfl
    norm_num at hx
  have hsq : 1 < x ^ 2 := by
    have h := sq_abs x
    nlinarith [abs_nonneg x]
  have hpos : 0 ≤ 1 / x + 1 := by
    have hxt : x * (1 / x) = 1 := mul_one_div_cancel hx0
    rcases lt_abs.mp hx with h | h
    · have : 0 < 1 / x := one_div_pos.mpr (by linarith)
      linarith
    · by_contra hc
      push_neg at hc
      nlinarith
  have h3 : x ^ 3 - x ^ 2 ≠ 0 := by
    rw [show x ^ 3 - x ^ 2 = x ^ 2 * (x - 1) by ring]
    exact mul_ne_zero (pow_ne_zero 2 hx0) (sub_ne_zero.mpr hx1)
  have h4 : x ^ 2 - 1 ≠ 0 := (show (0 : ℝ) < x ^ 2 - 1 by linarith).ne'
  rw [show 1 / x + 1 = Real.sqrt ((1 / x + 1) ^ 2) from (Real.sqrt_sq hpos).symm,
    ← Real.sqrt_div' _ (show (0 : ℝ) ≤ x ^ 2 - 1 by linarith)]
  congr 1
  field_simp
  ring
