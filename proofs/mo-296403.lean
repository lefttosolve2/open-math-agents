import OMAStatements.S_mo_296403
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_296403.main := by
  intro p hp0 hp1
  constructor
  · intro c
    have h1 : 1 ≤ |1 - c| + |c| := by
      have := abs_add_le (1 - c) c
      simp at this
      linarith
    have hm1 : min p (1 - p) ≤ p := min_le_left _ _
    have hm2 : min p (1 - p) ≤ 1 - p := min_le_right _ _
    have hm0 : 0 ≤ min p (1 - p) := le_min hp0 (by linarith)
    nlinarith [abs_nonneg (1 - c), abs_nonneg c]
  · rcases le_total p (1 - p) with h | h
    · refine ⟨0, ?_⟩
      rw [min_eq_left h]
      simp
    · refine ⟨1, ?_⟩
      rw [min_eq_right h]
      simp
