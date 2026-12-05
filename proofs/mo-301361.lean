import OMAStatements.S_mo_301361
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301361.main := by

  refine ⟨?_, by decide⟩
  first
    | decide +kernel
    | simp [Matrix.det_unique, Matrix.mul_apply, OMA.S_mo_301361.boundary, Fin.sum_univ_three]
