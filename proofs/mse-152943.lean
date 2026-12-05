import OMAStatements.S_mse_152943
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_152943.main := by
  intro p _
  exact ⟨fun x n => Iff.rfl, fun h n => (h n).symm, fun h1 h2 n => (h1 n).trans (h2 n)⟩
