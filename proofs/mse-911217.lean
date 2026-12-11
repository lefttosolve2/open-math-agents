import OMAStatements.S_mse_911217
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_911217.main := by
  intro f hf h0 h1
  have := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hf ⟨h1.le, h0.le⟩
  obtain ⟨x, hx, hfx⟩ := this
  exact ⟨x, hx, hfx⟩
