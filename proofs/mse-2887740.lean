import OMAStatements.S_mse_2887740
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2887740.main := by
  intro θ hc hd
  have hcs : Real.cos θ - Real.sin θ ≠ 0 := by
    intro h
    apply hd
    have : Real.cos θ ^ 2 - Real.sin θ ^ 2 = (Real.cos θ - Real.sin θ) * (Real.cos θ + Real.sin θ) := by ring
    rw [this, h, zero_mul]
  have h2 : 1 - Real.tan θ ≠ 0 := by
    rw [Real.tan_eq_sin_div_cos, one_sub_div hc]
    exact div_ne_zero hcs hc
  rw [div_eq_div_iff hd h2]
  nth_rewrite 1 [← Real.sin_sq_add_cos_sq θ]
  rw [Real.tan_eq_sin_div_cos]
  field_simp
  ring
