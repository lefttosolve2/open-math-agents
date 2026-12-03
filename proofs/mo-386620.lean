import OMAStatements.S_mo_386620
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_386620.main := by
  refine ⟨fun A B C => ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [OMA.S_mo_386620.omega, sub_mul, Matrix.trace_sub]
    have h1 : (A * B * C).trace = (B * C * A).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    have h2 : (B * A * C).trace = (C * B * A).trace := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    rw [h1, h2]
  · simp [OMA.S_mo_386620.omega]
  · simp only [OMA.S_mo_386620.omega, sub_mul, Matrix.trace_sub]
    have h1 : (A * B * A).trace = (B * A * A).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    rw [h1, sub_self]
  · refine ⟨Matrix.of ![![0,1,0],![0,0,0],![0,0,0]], Matrix.of ![![0,0,0],![1,0,0],![0,0,0]],
      Matrix.of ![![1/2,0,0],![0,-1/2,0],![0,0,0]], ?_, ?_, ?_, ?_⟩ <;>
    simp [OMA.S_mo_386620.omega, Matrix.trace, Fin.sum_univ_succ, Matrix.mul_apply] <;> norm_num
