import OMAStatements.S_mse_1342570
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1342570.main := by
  intro R _ a b ha
  obtain ⟨u, rfl⟩ := ha
  refine ⟨↑u⁻¹ * b, by simp, fun y hy => ?_⟩
  rw [← hy]
  simp
