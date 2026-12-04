import OMAStatements.S_mo_351608
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_351608.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg Complex.im (congrFun (congrFun h 0) 0)
    norm_num [OMA.S_mo_351608.X, OMA.S_mo_351608.Y, Matrix.mul_apply, Fin.sum_univ_two] at h1
  · intro h
    have h1 := congrArg Complex.re (congrFun (congrFun h 0) 1)
    norm_num [OMA.S_mo_351608.X, OMA.S_mo_351608.Z, Matrix.mul_apply, Fin.sum_univ_two] at h1
  · intro h
    have h1 := congrArg Complex.im (congrFun (congrFun h 0) 1)
    norm_num [OMA.S_mo_351608.Y, OMA.S_mo_351608.Z, Matrix.mul_apply, Fin.sum_univ_two] at h1
