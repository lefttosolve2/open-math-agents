import OMAStatements.S_mse_543170
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_543170.main := by
  intro G _
  exact ⟨MulEquiv.inv' G, fun x => rfl⟩
