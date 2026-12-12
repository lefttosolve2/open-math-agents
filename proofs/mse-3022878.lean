import OMAStatements.S_mse_3022878
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3022878.main := by
  intro α h
  have hc : Real.cos α ≠ 0 := by
    intro hc
    rw [Real.tan_eq_sin_div_cos, hc, div_zero] at h
    norm_num at h
  have hs : Real.sin α = 2 * Real.cos α := by
    rw [Real.tan_eq_sin_div_cos, div_eq_iff hc] at h
    exact h
  have hc2 : Real.cos α ^ 2 = 1 / 5 := by
    have h1 := Real.sin_sq_add_cos_sq α
    rw [hs] at h1
    linear_combination h1 / 5
  rw [hs]
  have hd : 3 * (2 * Real.cos α) + 2 * Real.cos α ≠ 0 := by
    intro h0
    apply hc
    linarith
  rw [div_eq_iff hd]
  linear_combination (6 * Real.cos α) * hc2
