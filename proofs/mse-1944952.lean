import OMAStatements.S_mse_1944952
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1944952.main := by
  intro a x ha1 ha3 h
  simp [Matrix.det_fin_three] at h
  have e : (a + 3) * (a - 1) * (x - (a + 2)) = 0 := by
    first
    | linear_combination h
    | linear_combination -h
  rcases mul_eq_zero.mp e with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd (by linarith : a = -3) ha3
    · exact absurd (by linarith : a = 1) ha1
  · linarith
