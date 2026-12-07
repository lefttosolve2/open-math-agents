import OMAStatements.S_mse_1596764
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1596764.main := by
  intro θ n
  rw [Complex.cos_add_sin_mul_I_pow]
  have h := Complex.cos_sq_add_sin_sq ((n : ℂ) * θ)
  have hp : (Complex.cos ((n : ℂ) * θ) + Complex.sin ((n : ℂ) * θ) * Complex.I) * (Complex.cos ((n : ℂ) * θ) - Complex.sin ((n : ℂ) * θ) * Complex.I) = 1 := by
    linear_combination h + (-(Complex.sin ((n : ℂ) * θ)) ^ 2) * Complex.I_sq
  rw [← eq_one_div_of_mul_eq_one_right hp]
  ring
