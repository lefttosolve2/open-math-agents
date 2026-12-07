import OMAStatements.S_mse_4104796
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4104796.main := by
  intro y
  have h : 0 < 1 + |y| := by positivity
  have hne : 1 + |y| ≠ 0 := h.ne'
  refine ⟨y / (1 + |y|), 1 / (1 + |y|), ⟨?_, ?_⟩, ⟨?_, ?_⟩, by positivity, ?_⟩
  · rw [le_div_iff₀ h]
    linarith [neg_abs_le y]
  · rw [div_le_iff₀ h]
    linarith [le_abs_self y]
  · rw [le_div_iff₀ h]
    linarith [abs_nonneg y]
  · rw [div_le_iff₀ h]
    linarith [abs_nonneg y]
  · rw [div_div_div_cancel_right₀ hne, div_one]
