import OMAStatements.S_mse_2211851
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2211851.main := by
  intro S _ h1 h2 a b
  have e1 : (a * b) * a = b := by
    calc (a * b) * a = (a * b) * ((a * b) * b) := by rw [h2 a b]
      _ = b := h1 b (a * b)
  calc a * b = ((a * b) * a) * a := (h2 (a * b) a).symm
    _ = b * a := by rw [e1]
