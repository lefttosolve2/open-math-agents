import OMAStatements.S_mse_1337212
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1337212.main := by
  intro H _ _ n e _
  haveI := FiniteDimensional.span_of_finite ℂ (Set.finite_range e)
  exact Submodule.closed_of_finiteDimensional _
