import OMAStatements.S_mse_381962
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_381962.main := by
  intro x hx0 hx1 h
  obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t := ⟨x / 2, by ring⟩
  rw [Real.cos_two_mul, Real.sin_two_mul] at h
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsc := Real.sin_sq_add_cos_sq t
  have key : Real.sin t = t * Real.cos t := by
    have h0 : Real.sin t * (Real.sin t - t * Real.cos t) = 0 := by
      linear_combination hsc - h / 4
    rcases mul_eq_zero.mp h0 with h1 | h1
    · linarith
    · linarith
  rcases lt_or_ge t (Real.pi / 2) with ht | ht
  · have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith, ht⟩
    have h2 := Real.lt_tan (by linarith) ht
    rw [Real.tan_eq_sin_div_cos, key, mul_div_assoc, div_self hc.ne', mul_one] at h2
    exact lt_irrefl _ h2
  · have hc : Real.cos t ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le ht (by linarith)
    have h3 : t * Real.cos t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc
    linarith
