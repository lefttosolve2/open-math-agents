import OMAStatements.S_mse_1393696
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1393696.main := by
  intro x h
  rw [abs_lt] at h ⊢
  obtain ⟨h1, h2⟩ := h
  have hx : 0 < x := by linarith
  constructor
  · have : (0.497 : ℝ) < 1 / x := by
      rw [lt_div_iff₀ hx]
      nlinarith
    norm_num at this ⊢
    linarith
  · have : 1 / x < (0.503 : ℝ) := by
      rw [div_lt_iff₀ hx]
      nlinarith
    norm_num at this ⊢
    linarith
