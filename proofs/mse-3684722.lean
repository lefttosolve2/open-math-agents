import OMAStatements.S_mse_3684722
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3684722.main := by
  constructor
  · intro h
    have := @h (0, 0) (3, 4) (by norm_num)
    simp at this
  · intro b
    refine ⟨(-b, -b), ?_⟩
    show 3 * (-b) - 4 * (-b) = b
    ring
