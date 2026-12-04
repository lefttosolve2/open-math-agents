import OMAStatements.S_mse_917847
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_917847.main := by
  intro a b c ha hb hc hs h
  have hc' : c = -a - b := by linarith
  subst hc'
  have hab : a + b ≠ 0 := by
    intro h0
    apply hc
    linarith
  have key : (a * b * (a + b)) * (5 * (a ^ 2 + a * b + b ^ 2) - 3) = 0 := by linear_combination h
  have hne : a * b * (a + b) ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hab
  have h2 := (mul_eq_zero.mp key).resolve_left hne
  linear_combination (2 / 5 : ℝ) * h2
