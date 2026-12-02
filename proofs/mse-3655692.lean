import OMAStatements.S_mse_3655692
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3655692.main := by
  rintro A S ⟨s⟩
  exact ⟨⟨fun a _ => a, fun a b h => congrFun h s⟩⟩
