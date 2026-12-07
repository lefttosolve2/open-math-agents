import OMAStatements.S_mse_2345175
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2345175.main := by
  intro c h
  rcases Int.even_or_odd c with ⟨k, hk⟩ | ho
  · exfalso
    apply h
    exact ⟨k ^ 4, by rw [hk]; ring⟩
  · exact ho
