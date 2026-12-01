import OMAStatements.S_mo_201564
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_201564.main := by
  intro x hx M
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max 1 (1 - M)) hx
  have h1 : 1 < x ^ n := lt_of_le_of_lt (le_max_left _ _) hn
  have hM : 1 - M < x ^ n := lt_of_le_of_lt (le_max_right _ _) hn
  refine ⟨n, ?_, ?_⟩
  · rintro rfl
    simp at h1
  · rw [pow_zero]
    linarith
