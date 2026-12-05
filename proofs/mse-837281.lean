import OMAStatements.S_mse_837281
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_837281.main := by
  intro θ hs
  have h := Real.sin_sq_add_cos_sq θ
  have hc : 1 - Real.cos θ ≠ 0 := by
    intro h0
    have hc1 : Real.cos θ = 1 := by linarith
    rw [hc1] at h
    apply hs
    have h9 : Real.sin θ ^ 2 = 0 := by linarith
    exact (pow_eq_zero_iff two_ne_zero).mp h9
  rw [← add_div]
  rw [div_eq_div_iff hc hs]
  nlinarith [h]
