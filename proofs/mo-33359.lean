import OMAStatements.S_mo_33359
import Mathlib

open OMA.S_mo_33359

theorem OMA.solution : type_of% @OMA.S_mo_33359.main := by
  intro n K h
  unfold alternatingInverse
  have hg := geom_sum_mul (1 - K) n
  rw [h] at hg
  have e : (1 - K) - 1 = -K := by abel
  rw [e, mul_neg] at hg
  have := congrArg Neg.neg hg
  simpa using this
