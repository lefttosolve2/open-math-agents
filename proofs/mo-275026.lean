import OMAStatements.S_mo_275026
import Mathlib

-- Proof against a statement another account has sent (pull request 146106); not merged yet.

theorem OMA.solution : type_of% @OMA.S_mo_275026.main := by
  refine ⟨fun u _ _ => ?_, ?_⟩
  · rw [integral_id]
    nlinarith [sq_nonneg (u - 1 / 3)]
  · rw [integral_id]
    norm_num
