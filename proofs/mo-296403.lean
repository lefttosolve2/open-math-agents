import OMAStatements.S_mo_296403
import Mathlib

open OMA.S_mo_296403


theorem OMA.solution : type_of% @OMA.S_mo_296403.main := by
  intro p hp hp1
  constructor
  · intro c
    have hm1 : min p (1-p) ≤ p := min_le_left _ _
    have hm2 : min p (1-p) ≤ 1 - p := min_le_right _ _
    have hm0 : 0 ≤ min p (1-p) := le_min hp (by linarith)
    have habs : 1 ≤ |1 - c| + |c| := by
      have := abs_add_le (1 - c) c
      simp at this; linarith
    nlinarith [mul_le_mul_of_nonneg_right hm1 (abs_nonneg (1-c)),
      mul_le_mul_of_nonneg_right hm2 (abs_nonneg c), mul_le_mul_of_nonneg_left habs hm0]
  · rcases le_total p (1/2) with h | h
    · refine ⟨0, ?_⟩
      rw [min_eq_left (by linarith)]; simp
    · refine ⟨1, ?_⟩
      rw [min_eq_right (by linarith)]; simp
