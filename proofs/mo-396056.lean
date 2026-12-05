import OMAStatements.S_mo_396056
import Mathlib

open OMA.S_mo_396056


theorem OMA.solution : type_of% @OMA.S_mo_396056.main := by
  intro ε hε
  refine ⟨ε/2, by linarith, by linarith, fun x hx1 hx2 => ?_⟩
  have hx : x ≠ 0 := by intro h; rw [h, abs_zero] at hx1; linarith
  rw [(hasDerivAt_abs hx).deriv]
  rcases hx.lt_or_gt with h | h
  · rw [sign_neg h]; norm_num
  · rw [sign_pos h]; norm_num
