import OMAStatements.S_mo_221884
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_221884.main := by

  intro x y
  refine ⟨by ring, by ring, ?_⟩
  intro h
  rcases h with h | h
  · have hx : 0 < x ^ 2 := by positivity
    nlinarith [sq_nonneg y]
  · have hy : 0 < y ^ 2 := by positivity
    nlinarith [sq_nonneg x]
