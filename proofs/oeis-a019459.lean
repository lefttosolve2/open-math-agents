import OMAStatements.S_oeis_a019459
import Mathlib

open OMA.S_oeis_a019459 PowerSeries

/-- The constant terms differ: `0` on the left (offset 1), `P(0)/Q(0) = 1` on the right. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a019459.main) := by
  intro h
  have h0 := congrArg (coeff 0) h
  rw [coeff_mk, if_pos rfl, coeff_zero_eq_constantCoeff_apply, map_mul,
    PowerSeries.constantCoeff_inv] at h0
  have hP : constantCoeff P = 1 := by simp [P]
  have hQ : constantCoeff Q = 1 := by simp [Q]
  rw [hP, hQ] at h0
  norm_num at h0
