import OMAStatements.S_mo_296403
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_296403.main := by
  intro p hp0 hp1
  refine ⟨fun c => ?_, ?_⟩
  · have h1 : 1 ≤ |1 - c| + |c| := by
      have h := abs_add_le (1 - c) c
      simp at h
      linarith
    rcases le_total p (1 - p) with h | h
    · rw [min_eq_left h]
      nlinarith [abs_nonneg c, abs_nonneg (1 - c)]
    · rw [min_eq_right h]
      nlinarith [abs_nonneg c, abs_nonneg (1 - c)]
  · rcases le_total p (1 - p) with h | h
    · exact ⟨0, by rw [min_eq_left h]; simp⟩
    · exact ⟨1, by rw [min_eq_right h]; simp⟩
