import OMAStatements.S_mo_214942
import Mathlib

open OMA.S_mo_214942

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_214942.main := by
  intro t ht m
  have ha : 0 < 1 / (4 * t) := by positivity
  have h := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact ha (m : ℝ)).mul_const
    (1 / Real.sqrt (4 * Real.pi * t))
  rw [zero_mul] at h
  refine h.congr (fun x => ?_)
  rw [Real.rpow_natCast]
  have e : -(1 / (4 * t)) * x ^ 2 = -x ^ 2 / (4 * t) := by ring
  rw [e]
  ring
