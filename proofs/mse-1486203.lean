import OMAStatements.S_mse_1486203
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1486203.main := by
  refine ⟨(-2, -5), by norm_num, ?_⟩
  rintro ⟨x, y⟩ ⟨h1, h2, h3⟩
  have h1' : (x - 1) ^ 2 + (y + 1) ^ 2 = 25 := h1
  have h3' : y = -3 / 4 * x - 13 / 2 := h3
  have hx : (x + 2) ^ 2 = 0 := by
    rw [h3'] at h1'
    linear_combination (16 / 25) * h1'
  have hx' : x = -2 := by
    have := (pow_eq_zero_iff two_ne_zero).mp hx
    linarith
  have hy : y = -5 := by
    rw [h3', hx']
    norm_num
  rw [hx', hy]
