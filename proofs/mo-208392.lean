import OMAStatements.S_mo_208392
import Mathlib

/-!
Over an algebraically closed field the characteristic polynomial splits, so these are the Mathlib
theorems Matrix.det_eq_prod_roots_charpoly and Matrix.trace_eq_sum_roots_charpoly.
-/

theorem OMA.solution : type_of% @OMA.S_mo_208392.main :=
  fun _ A => ⟨Matrix.det_eq_prod_roots_charpoly A, Matrix.trace_eq_sum_roots_charpoly A⟩
