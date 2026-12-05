import OMAStatements.S_mo_430534
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_430534.main := by
  refine ⟨1, 1, by simp, by simp, fun f => ?_⟩
  by_cases h : f 1 1 = 8
  · refine ⟨-1, 1, 1, -1, ⟨by simp, by simp, ?_, by simp, by simp⟩, ?_⟩
    · intro i j hij
      have hne : i ≠ j := ne_of_gt hij
      simp [Matrix.one_apply, hne]
    · rw [h]
      simp [OMA.S_mo_430534.objective, Fin.sum_univ_two, Matrix.one_apply]
  · refine ⟨1, 1, 1, 1, ⟨by simp, by simp, ?_, by simp, by simp⟩, ?_⟩
    · intro i j hij
      have hne : i ≠ j := ne_of_gt hij
      simp [Matrix.one_apply, hne]
    · intro h2
      apply h
      rw [← h2]
      simp [OMA.S_mo_430534.objective, Fin.sum_univ_two, Matrix.one_apply]
      norm_num
