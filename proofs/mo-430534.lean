import OMAStatements.S_mo_430534
import Mathlib

open OMA.S_mo_430534 in
theorem OMA.solution : type_of% @OMA.S_mo_430534.main := by
  refine ⟨1, 1, by simp, by simp, ?_⟩
  intro f
  have tri : ∀ i j : Fin 2, j < i → (1 : Matrix (Fin 2) (Fin 2) ℝ) i j = 0 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) i j = 0 := by
    intro i j h
    exact ⟨Matrix.one_apply_ne h.ne', Matrix.one_apply_ne h.ne'⟩
  by_cases h : f 1 1 = 8
  · refine ⟨-1, 1, 1, -1, ⟨by simp, by simp, tri, by simp, by simp⟩, ?_⟩
    rw [h]
    simp [objective, Fin.sum_univ_two, Matrix.one_apply]
  · refine ⟨1, 1, 1, 1, ⟨by simp, by simp, tri, by simp, by simp⟩, ?_⟩
    have : objective (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 1 = 8 := by
      simp [objective, Fin.sum_univ_two, Matrix.one_apply]
      norm_num
    rw [this]
    exact fun e => h e.symm
