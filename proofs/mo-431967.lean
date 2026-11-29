import OMAStatements.S_mo_431967
import Mathlib

open OMA.S_mo_431967

theorem OMA.solution : type_of% @OMA.S_mo_431967.main := by
  intro f hf hpos x hx
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact (continuous_const.mul hf).intervalIntegrable _ _
  · exact (hf.mul (by fun_prop)).intervalIntegrable _ _
  · intro t ht
    have h0 := hpos t ht
    have h1 : 1 ≤ Real.exp (x * t) := Real.one_le_exp (mul_nonneg hx ht.1)
    have h2 : Real.exp 1 ≤ Real.exp (Real.exp (x * t)) := Real.exp_le_exp.2 h1
    nlinarith
