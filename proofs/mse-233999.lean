import OMAStatements.S_mse_233999
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_233999.main := by
  intro x
  have ht : ((Real.sqrt 2 : ℂ) / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  generalize (Real.sqrt 2 : ℂ) / 2 = t at ht ⊢
  have p1 : (x - t * (1 + Complex.I)) * (x - t * (1 - Complex.I)) = x ^ 2 - 2 * t * x + 1 := by
    linear_combination (-t ^ 2) * Complex.I_sq + 2 * ht
  have p2 : (x - t * (-1 + Complex.I)) * (x - t * (-1 - Complex.I)) = x ^ 2 + 2 * t * x + 1 := by
    linear_combination (-t ^ 2) * Complex.I_sq + 2 * ht
  have hf : x ^ 4 + 1 = ((x - t * (1 + Complex.I)) * (x - t * (1 - Complex.I))) *
      ((x - t * (-1 + Complex.I)) * (x - t * (-1 - Complex.I))) := by
    rw [p1, p2]
    linear_combination 4 * x ^ 2 * ht
  rw [hf]
  simp only [mul_eq_zero, sub_eq_zero, or_assoc]
