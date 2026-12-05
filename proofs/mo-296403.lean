import OMAStatements.S_mo_296403
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_296403.main := by
  intro p hp hp1
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  refine ⟨?_, ?_⟩
  · intro c
    rcases le_total p (1 - p) with h | h
    · rw [min_eq_left h]
      rcases abs_cases (1 - c) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases abs_cases c with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        rw [h1, h2] <;> nlinarith
    · rw [min_eq_right h]
      rcases abs_cases (1 - c) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases abs_cases c with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        rw [h1, h2] <;> nlinarith
  · rcases le_total p (1 - p) with h | h
    · refine ⟨0, ?_⟩
      rw [min_eq_left h]
      simp
    · refine ⟨1, ?_⟩
      rw [min_eq_right h]
      simp
