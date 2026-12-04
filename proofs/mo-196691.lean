import OMAStatements.S_mo_196691
import Mathlib

open OMA.S_mo_196691

theorem OMA.solution : type_of% @OMA.S_mo_196691.main := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [M, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_three, M]
    ring