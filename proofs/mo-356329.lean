import OMAStatements.S_mo_356329
import Mathlib

-- The differences are (c - a) * (d - b) and (b - a) * (d - c), both nonnegative.

theorem OMA.solution : type_of% @OMA.S_mo_356329.main := by
  intro a b c d hab hbc hcd
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr (hab.trans hbc)) (sub_nonneg.mpr (hbc.trans hcd))]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)]
