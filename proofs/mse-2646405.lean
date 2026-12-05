import OMAStatements.S_mse_2646405
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2646405.main := by
  intro a c b hb hc
  exact dvd_sub (dvd_add (dvd_pow_self a two_ne_zero) (dvd_mul_of_dvd_right hb 3)) (dvd_mul_of_dvd_right hc _)
