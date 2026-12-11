import OMAStatements.S_mse_704732
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_704732.main := by
  intro x hc ht
  rw [Real.tan_eq_sin_div_cos] at ht ⊢
  have hc2 : Real.cos x ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have h1 : Real.cos x ^ 2 - Real.sin x ^ 2 ≠ 0 := by
    intro h
    apply ht
    rw [div_pow, div_eq_one_iff_eq hc2]
    linarith
  rw [div_pow, one_sub_div hc2, div_div_eq_mul_div, mul_div_cancel_left₀ _ h1]
