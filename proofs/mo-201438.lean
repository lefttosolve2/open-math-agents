import OMAStatements.S_mo_201438
import Mathlib

open OMA.S_mo_201438

theorem OMA.solution : type_of% @OMA.S_mo_201438.main := by
  intro n P t hP
  simp [sub_mul, mul_sub, hP, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  ring
