import OMAStatements.S_mo_432995
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_432995.main := by

  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  intro x y hk h
  obtain ⟨k, hk⟩ := hk
  rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases y with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rw [h1, h2] <;> omega
