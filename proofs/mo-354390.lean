import OMAStatements.S_mo_354390
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_354390.main := fun α _ hα n => by
  have : α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n = 0 := by linear_combination α ^ n * hα
  have := Int.floor_le (α ^ (n + 3)); have := Int.lt_floor_add_one (α ^ (n + 3))
  have := Int.floor_le (α ^ (n + 2)); have := Int.lt_floor_add_one (α ^ (n + 2))
  have := Int.floor_le (α ^ (n + 1)); have := Int.lt_floor_add_one (α ^ (n + 1))
  have := Int.floor_le (α ^ n); have := Int.lt_floor_add_one (α ^ n)
  exact Finset.prod_eq_zero (Finset.mem_Icc.2 ⟨((Int.cast_lt (R := ℝ)).1 (by push_cast; linarith)).le,
    ((Int.cast_lt (R := ℝ)).1 (by push_cast; linarith)).le⟩) (sub_self _)
