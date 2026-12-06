import OMAStatements.S_mse_1198192
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1198192.main := by
  rintro ⟨e⟩
  have : Countable ℝ := e.symm.injective.countable
  exact Cardinal.not_countable_real Set.countable_univ
