import OMAStatements.S_mse_1739887
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1739887.main := by
  rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
  exact ⟨q ^ 2, by simp⟩
