import OMAStatements.S_mse_2417230
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2417230.main := by
  intro α A B C h
  exact ⟨fun x hx => (h hx).1, fun x hx => (h hx).2⟩
