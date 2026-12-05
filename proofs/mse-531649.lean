import OMAStatements.S_mse_531649
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_531649.main := by
  intro V _ _ _ T h
  have h1 := LinearMap.finrank_range_add_finrank_ker T
  rw [h] at h1
  exact ⟨_, h1.symm⟩
