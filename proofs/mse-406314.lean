import OMAStatements.S_mse_406314
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_406314.main := by
  refine ⟨!![1, 0; 0, 0], !![0, 0; 0, 1], ?_, ?_, ?_⟩
  · simp [Matrix.det_fin_two]
  · simp [Matrix.det_fin_two]
  · rw [Matrix.det_fin_two]
    simp
