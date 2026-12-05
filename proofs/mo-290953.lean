import OMAStatements.S_mo_290953
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_290953.main := by
  intro I J _ r q α hα hα' hr hq hsr hsq i
  constructor
  · intro j
    exact add_nonneg (mul_nonneg hα (hr j)) (mul_nonneg (sub_nonneg.mpr hα') (hq i j))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsr, hsq i]
    ring
