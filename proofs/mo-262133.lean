import OMAStatements.S_mo_262133
import Mathlib

-- Problem: mo-262133, the mean of N copies of t is t, and ((w+t)^2+(w-t)^2)/2 - w^2 = t^2
-- Upstream: formal-conjectures statements/mo-262133.lean:0 (declaration OMA.S_mo_262133.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_262133.main := by
  intro N w t hN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  constructor
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  · ring
