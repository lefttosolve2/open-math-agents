import OMAStatements.S_mse_1837707
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1837707.main := by
  intro x
  rw [Int.odd_iff, Int.odd_iff]
  omega
