import OMAStatements.S_mo_450773
import Mathlib

open OMA.S_mo_450773

theorem OMA.solution : type_of% @OMA.S_mo_450773.main := by
  intro A _ _ a b c hl hr
  constructor
  · intro x hx
    have hx' : b x ≠ 0 := by simpa using hx
    exact a.bijective.comp ((hl (b x) hx').comp c.bijective)
  · intro y hy
    have hy' : c y ≠ 0 := by simpa using hy
    exact a.bijective.comp ((hr (c y) hy').comp b.bijective)