import OMAStatements.S_mse_2133205
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2133205.main := by
  intro R S _ _ _
  exact ⟨(integralClosure R S).toSubring, fun x => Iff.rfl⟩
