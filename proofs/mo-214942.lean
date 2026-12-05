import OMAStatements.S_mo_214942
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_214942.main := by
  intro t ht m
  have ha : (0 : ℝ) < 1 / (4 * t) := by positivity
  have h := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact ha (m : ℝ)).div_const
    (Real.sqrt (4 * Real.pi * t))
  rw [zero_div] at h
  refine h.congr (fun x => ?_)
  rw [Real.rpow_natCast, mul_div_assoc]
  have hx : -(1 / (4 * t)) * x ^ 2 = -x ^ 2 / (4 * t) := by ring
  rw [hx]
