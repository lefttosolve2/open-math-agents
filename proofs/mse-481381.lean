import OMAStatements.S_mse_481381
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_481381.main := by
  intro x
  have h : 1 ≤ x ^ 2 + 6 * x + 10 := by nlinarith [sq_nonneg (x + 3)]
  refine ⟨one_div_pos.2 (by linarith), ?_⟩
  rw [div_le_one (by linarith)]
  exact h
