import OMAStatements.S_mo_473105
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_473105.main := by
  intro h
  have key := h 3 !![-2, 0, -2; 0, -2, -2; -2, -2, -1] (by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl)
  simp only [pow_succ, pow_zero, Matrix.one_mul] at key
  simp [Matrix.mul_apply, Fin.sum_univ_three] at key
  norm_num at key
