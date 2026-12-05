import OMAStatements.S_mse_2893733
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2893733.main := by
  intro α A B
  ext x
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB]
