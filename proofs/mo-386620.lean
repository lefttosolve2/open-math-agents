import OMAStatements.S_mo_386620
import Mathlib

open OMA.S_mo_386620 in
theorem OMA.solution : type_of% @OMA.S_mo_386620.main := by
  refine ⟨fun A B C => ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [OMA.S_mo_386620.omega]
    rw [sub_mul, sub_mul, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_mul_cycle B C A, Matrix.trace_mul_cycle B A C]
  · simp only [OMA.S_mo_386620.omega]
    rw [sub_self, zero_mul, Matrix.trace_zero]
  · simp only [OMA.S_mo_386620.omega]
    rw [sub_mul, Matrix.trace_sub, Matrix.trace_mul_comm (A * B) A,
      Matrix.mul_assoc B A A, Matrix.trace_mul_comm B (A * A), Matrix.mul_assoc A A B,
      sub_self]
  · refine ⟨!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 1, 0, 0; 0, 0, 0],
      !![1 / 2, 0, 0; 0, -1 / 2, 0; 0, 0, 0], ?_, ?_, ?_, ?_⟩
    · simp [Matrix.trace, Fin.sum_univ_three]
    · simp [Matrix.trace, Fin.sum_univ_three]
    · simp [Matrix.trace, Fin.sum_univ_three]
      norm_num
    · simp [OMA.S_mo_386620.omega, Matrix.trace, Fin.sum_univ_three]
      norm_num
