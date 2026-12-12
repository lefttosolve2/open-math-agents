import OMAStatements.S_mse_92608
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_92608.main := by
  intro a b c ha hab hb hba hc hca
  have h := mul_nonneg (mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb)) (sub_nonneg.2 hc)
  nlinarith [h, hab]
