import OMAStatements.S_mse_3866244
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3866244.main := by
  intro a b ha hab
  by_contra h
  push_neg at h
  nlinarith [mul_nonneg ha.le (neg_nonneg.mpr h)]
