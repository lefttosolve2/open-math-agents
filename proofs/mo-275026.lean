import OMAStatements.S_mo_275026
import Mathlib

-- The integral of z from u to 1 is (1 - u^2)/2, so the expression is
-- 2/3 - (3u - 1)^2 / 6, with equality at u = 1/3.

theorem OMA.solution : type_of% @OMA.S_mo_275026.main := by
  constructor
  · intro u _ _
    rw [integral_id]
    nlinarith [sq_nonneg (3 * u - 1)]
  · rw [integral_id]
    norm_num
