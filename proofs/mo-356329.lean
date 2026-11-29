import OMAStatements.S_mo_356329
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_356329.main := by
  intro a b c d h1 h2 h3
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr (h1.trans h2)) (sub_nonneg.mpr (h2.trans h3))]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h3)]
