import OMAStatements.S_mo_386620
import Mathlib

open OMA.S_mo_386620

private lemma cyc (A B C : Mat) : omega A B C = omega B C A := by
  simp only [omega, sub_mul, Matrix.trace_sub]
  congr 1
  · rw [Matrix.mul_assoc, Matrix.trace_mul_comm A]
  · rw [Matrix.mul_assoc C, Matrix.trace_mul_comm C]

private lemma dup (A C : Mat) : omega A A C = 0 := by simp [omega]

theorem OMA.solution : type_of% @OMA.S_mo_386620.main := by
  constructor
  · intro A B C
    exact ⟨cyc A B C, dup A C, (cyc A A B).symm.trans (dup A B)⟩
  · refine ⟨!![0,1,0;0,0,0;0,0,0], !![0,0,0;0,0,1;0,0,0], !![0,0,0;0,0,0;1,0,0], ?_⟩
    norm_num [Matrix.trace, omega, Matrix.mul_apply, Fin.sum_univ_three]
    trivial
