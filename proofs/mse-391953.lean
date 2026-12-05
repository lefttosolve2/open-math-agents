import OMAStatements.S_mse_391953
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_391953.main := by
  intro n u v a b hab h
  rcases hab with ha | hb
  · left
    refine ⟨-b / a, ?_⟩
    ext i
    have hi := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    rw [div_mul_eq_mul_div, eq_div_iff ha]
    linear_combination hi
  · right
    refine ⟨-a / b, ?_⟩
    ext i
    have hi := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    rw [div_mul_eq_mul_div, eq_div_iff hb]
    linear_combination hi
