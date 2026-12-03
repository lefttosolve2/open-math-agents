import OMAStatements.S_mo_429681
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_429681.main := by
  refine ⟨(Polynomial.X : Polynomial ℤ) - 4, ?_⟩
  ring
