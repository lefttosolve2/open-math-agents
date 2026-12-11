import OMAStatements.S_mse_1688685
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1688685.main := by
  intro a b c x y z ha hxy hxz hyz hx hy hz
  have h1 : (x - y) * (a * (x + y) + b) = 0 := by linear_combination hx - hy
  have h2 : (x - z) * (a * (x + z) + b) = 0 := by linear_combination hx - hz
  have h3 : a * (x + y) + b = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd (sub_eq_zero.mp h) hxy
    · exact h
  have h4 : a * (x + z) + b = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd (sub_eq_zero.mp h) hxz
    · exact h
  have h5 : a * (y - z) = 0 := by linear_combination h3 - h4
  rcases mul_eq_zero.mp h5 with h | h
  · exact ha h
  · exact hyz (sub_eq_zero.mp h)
