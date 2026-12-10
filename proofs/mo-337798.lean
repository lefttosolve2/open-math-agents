import OMAStatements.S_mo_337798
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_337798.main := by
  intro R _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_337798.shift, Matrix.mul_apply, Fin.sum_univ_three]
