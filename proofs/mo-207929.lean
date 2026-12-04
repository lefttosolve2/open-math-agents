import OMAStatements.S_mo_207929
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_207929.main := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  have e : (5 : ℚ) / (3 * 5) - 3 / (3 * 1) = -(2 / 3) := by norm_num
  rw [e, abs_neg, abs_of_pos (by norm_num)]
