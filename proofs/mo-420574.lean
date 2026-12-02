import OMAStatements.S_mo_420574
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_420574.main :=
  fun _ _ μ ν _ _ h => Measure.withDensity_rnDeriv_eq μ ν h
