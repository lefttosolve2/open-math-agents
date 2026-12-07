import OMAStatements.S_mse_2902651
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2902651.main := by
  intro n A h1 h2
  have hA : A ^ 2 = 1 := by
    have e : A ^ 2 - 1 = (1 - A) * (A ^ 4 - 1) + A * ((A ^ 3 + 1) * (A - 1)) := by noncomm_ring
    rw [h1, h2, sub_self, mul_zero, mul_zero, add_zero] at e
    exact sub_eq_zero.mp e
  have hd : A.det ^ 2 = 1 := by rw [← Matrix.det_pow, hA, Matrix.det_one]
  have hf : (A.det - 1) * (A.det + 1) = 0 := by linear_combination hd
  rcases mul_eq_zero.mp hf with h | h
  · left
    linear_combination h
  · right
    linear_combination h
