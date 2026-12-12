import OMAStatements.S_mse_434721
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_434721.main := by
  intro a L h
  have h2 := (h.comp (Filter.tendsto_add_atTop_nat 1)).sub h
  simpa using h2
