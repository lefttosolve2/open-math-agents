import OMAStatements.S_mo_386620
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_386620.main := by
  refine ⟨fun A B C => ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [OMA.S_mo_386620.omega, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]; ring
  · simp [OMA.S_mo_386620.omega]
  · simp [OMA.S_mo_386620.omega, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]; ring
  · refine ⟨!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 1, 0, 0; 0, 0, 0],
      !![1/2, 0, 0; 0, -1/2, 0; 0, 0, 0], ?_, ?_, ?_, ?_⟩ <;>
    simp [OMA.S_mo_386620.omega, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
