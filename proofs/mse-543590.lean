import OMAStatements.S_mse_543590
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_543590.main := by
  refine ⟨fun s => ⟨(s, ∅), by simp⟩, fun h => ?_⟩
  have h1 := @h ({0}, ∅) (∅, {0}) (by simp)
  simp at h1
