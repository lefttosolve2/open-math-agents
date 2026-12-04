import OMAStatements.S_mo_325231
import Mathlib

open OMA.S_mo_325231


theorem OMA.solution : type_of% @OMA.S_mo_325231.main := by
  intro x y z
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
    first | ring1 | linear_combination (-y^2) * Complex.I_sq
