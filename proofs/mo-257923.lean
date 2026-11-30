import OMAStatements.S_mo_257923
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_257923.main := by
  intro a
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp [PowerSeries.coeff_mk]
  | succ n =>
    simp [PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul, Finset.sum_range_succ]
