import OMAStatements.S_oeis_a019459
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a019459.main) := by
  intro h
  have h0 := congrArg PowerSeries.constantCoeff h
  rw [map_mul, PowerSeries.constantCoeff_inv] at h0
  simp [OMA.S_oeis_a019459.P, OMA.S_oeis_a019459.Q] at h0
