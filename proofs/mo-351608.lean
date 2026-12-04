import OMAStatements.S_mo_351608
import Mathlib

open OMA.S_mo_351608

theorem OMA.solution : type_of% @OMA.S_mo_351608.main := by
  constructor
  · intro h
    have h' := congrFun (congrFun h 0) 0
    simp [X, Y, Matrix.mul_apply, Fin.sum_univ_two] at h'
    have hi := congrArg Complex.im h'
    norm_num at hi
  constructor
  · intro h
    have h' := congrFun (congrFun h 0) 1
    norm_num [X, Z, Matrix.mul_apply, Fin.sum_univ_two] at h'
  · intro h
    have h' := congrFun (congrFun h 0) 1
    simp [Y, Z, Matrix.mul_apply, Fin.sum_univ_two] at h'
    have hi := congrArg Complex.im h'
    norm_num at hi