import OMAStatements.S_mse_160471
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_160471.main := by
  intro R _ f h
  exact PowerSeries.isUnit_iff_constantCoeff.2 h
