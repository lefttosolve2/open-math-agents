import OMAStatements.S_mse_1237864
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1237864.main := by
  intro S hS
  obtain ⟨M, hM⟩ := hS
  refine ⟨1 - M, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have := hM hs
  show 1 - M ≤ 1 - s
  linarith
