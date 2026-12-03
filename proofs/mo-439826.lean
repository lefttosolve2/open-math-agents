import OMAStatements.S_mo_439826
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_439826.main := by
  refine ⟨?_, ?_⟩
  · intro v h1 h3 h
    rw [h1, h3] at h
    have h4 : 4 * (v 0 * v 0 - v 2 * v 2) = -2 := by linear_combination h
    omega
  · intro m hm v h1 h3
    refine ⟨?_, ?_⟩
    · have : m * (v 1 - 2 * v 0) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hm
      · linarith
    · have : m * (v 3 + 2 * v 2) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hm
      · linarith

