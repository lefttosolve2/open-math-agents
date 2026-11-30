import OMAStatements.S_mo_420574
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_420574.main := by
  intro α _ μ ν _ _ h
  exact MeasureTheory.Measure.withDensity_rnDeriv_eq μ ν h
