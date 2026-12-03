import OMAStatements.S_mse_151278
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_151278.main := by
  have h := Set.countable_setOf_finite_subset (Set.countable_univ : (Set.univ : Set ℚ).Countable)
  simpa using h
