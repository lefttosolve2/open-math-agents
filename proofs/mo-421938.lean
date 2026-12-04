import OMAStatements.S_mo_421938
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_421938.main := by
  intro x y t hx hy ht
  constructor
  · simp
  · refine div_pos ?_ (Real.sqrt_pos.mpr (by positivity))
    rw [sub_pos, Real.exp_lt_exp]
    have h4t : 0 < 4 * t := by positivity
    rw [div_lt_div_iff_of_pos_right h4t]
    nlinarith
