import OMAStatements.S_mo_166116
import Mathlib

open OMA.S_mo_166116 in
theorem OMA.solution : type_of% @OMA.S_mo_166116.main := by
  refine ⟨fun i => by fin_cases i <;> norm_num [u, v], by simp [Fin.sum_univ_two, u, v], ?_⟩
  rintro ⟨s, hs, q, h1, h2⟩
  have a := h1 1; have b := h2 1
  simp [u, v] at a b
  rcases a with a | a
  · exact hs a
  · rw [a] at b; simp at b
