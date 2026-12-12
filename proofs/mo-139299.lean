import OMAStatements.S_mo_139299
import Mathlib

-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_139299.main := by
  refine ⟨Real.sqrt 2 / 2, ?_, ?_⟩
  · have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num); nlinarith
  · intro x y h
    have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    nlinarith [sq_nonneg (x - y)]
