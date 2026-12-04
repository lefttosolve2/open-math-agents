import OMAStatements.S_mo_420110
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_420110.main := by
  intro Ω _ n F h
  refine ⟨fun i j x => F x i j, h, ?_⟩
  intro x
  simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single (F x)
