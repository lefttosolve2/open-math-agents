import OMAStatements.S_mse_684759
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_684759.main := by
  intro X
  refine ⟨fun A B C => symmDiff_assoc A B C, fun A B => symmDiff_comm A B, fun A => ⟨?_, ?_⟩, fun A => ?_⟩
  · ext x
    simp [symmDiff]
  · ext x
    simp [symmDiff]
  · ext x
    simp [symmDiff]
