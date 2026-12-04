import OMAStatements.S_mse_13107
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_13107.main := by
  intro a b c x y z ha hb hc hne e1 e2 e3
  have hd : a * b + b * c - 2 * a * c = 0 := by
    by_contra hd
    have hy : y * (a * b + b * c - 2 * a * c) = 0 := by
      linear_combination (b - c) * e2 - (b - c) * e1 + (b - a) * e3 - (b - a) * e2
    have hz : z * (a * b + b * c - 2 * a * c) = 0 := by
      linear_combination (4 * c - 3 * b) * e2 - (4 * c - 3 * b) * e1 - (3 * b - 2 * a) * e3 + (3 * b - 2 * a) * e2
    have hy0 : y = 0 := (mul_eq_zero.mp hy).resolve_right hd
    have hz0 : z = 0 := (mul_eq_zero.mp hz).resolve_right hd
    have hx0 : x = 0 := by rw [hy0, hz0] at e1; linarith
    exact hne (by rw [hx0, hy0, hz0])
  rw [div_add_div _ _ ha hc, div_eq_div_iff hb (mul_ne_zero ha hc)]
  linear_combination (-1 : ℝ) * hd
