import OMAStatements.S_mse_667094
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_667094.main := by
  refine ⟨fun h => ?_⟩
  have h0 : (1 : ℝ) • (1 : ℕ) + (-1 : ℝ) • (1 : ℕ) = 0 := by
    rw [← add_smul]
    norm_num
  rw [one_smul] at h0
  omega
