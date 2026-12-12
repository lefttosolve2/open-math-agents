import OMAStatements.S_mse_1105819
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1105819.main := by
  intro A f hs h
  funext x
  obtain ⟨y, rfl⟩ := hs x
  exact congrFun h y
