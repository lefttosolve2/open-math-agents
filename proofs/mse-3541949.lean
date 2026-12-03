import OMAStatements.S_mse_3541949
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3541949.main := by
  intro n hn
  exact (Complex.isPrimitiveRoot_exp n (by omega)).geom_sum_eq_zero hn
