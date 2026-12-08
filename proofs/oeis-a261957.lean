import OMAStatements.S_oeis_a261957
import Mathlib

open PowerSeries

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a261957.main) := by
  intro h
  have h0 := congrArg (PowerSeries.constantCoeff (R := ℤ)) h.2
  simp at h0
