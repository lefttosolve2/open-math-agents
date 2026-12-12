import OMAStatements.S_mo_34968
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_34968.main := by
  refine ⟨?_, ?_⟩
  · intro E _ _ x y h
    have h1 := norm_sub_le x y
    nlinarith [norm_nonneg x, norm_nonneg y, sq_nonneg (‖x‖ - ‖y‖), norm_nonneg (x - y)]
  · exact ⟨1, -1, by norm_num, by norm_num⟩
