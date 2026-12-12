import OMAStatements.S_mo_408581
import Mathlib

open OMA.S_mo_408581

set_option maxHeartbeats 20000000 in
theorem OMA.solution : type_of% @OMA.S_mo_408581.main := by
  intro k x hk hK hx
  interval_cases k <;> interval_cases x <;>
    norm_num [r, D, Matrix.det_unique, Matrix.det_fin_two, Matrix.det_fin_three,
      Matrix.det_succ_row_zero, Finset.prod_Icc_succ_top, Fin.sum_univ_succ] <;>
    simp [Fin.succAbove, Nat.choose] <;> norm_num [Nat.choose]
