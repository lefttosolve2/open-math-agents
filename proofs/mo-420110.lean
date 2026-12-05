import OMAStatements.S_mo_420110
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_420110.main := by
  intro Ω _ n F h
  refine ⟨fun i j x => F x i j, h, ?_⟩
  intro x
  ext a b
  simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, ite_and, mul_ite, smul_eq_mul]
