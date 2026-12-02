import OMAStatements.S_mse_3929735
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3929735.main := by
  intro a b ha0 ha1 hb0 hb1
  nlinarith [mul_nonneg ha0 (sub_nonneg.2 hb1), mul_nonneg hb0 (sub_nonneg.2 ha1)]
