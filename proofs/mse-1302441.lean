import OMAStatements.S_mse_1302441
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1302441.main := by
  refine ⟨fun x => ⟨0, by simp⟩, ?_, ?_⟩
  · rintro x y ⟨n, h⟩
    exact ⟨-n, by rw [h]; push_cast; ring⟩
  · rintro x y z ⟨n, h1⟩ ⟨m, h2⟩
    exact ⟨n + m, by rw [h2, h1]; push_cast; ring⟩
