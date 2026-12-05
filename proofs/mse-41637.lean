import OMAStatements.S_mse_41637
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_41637.main := by
  intro a b c z
  constructor
  · intro h
    have h' := congrArg (starRingEnd ℂ) h
    simpa using h'
  · intro h
    have h' := congrArg (starRingEnd ℂ) h
    simpa using h'
