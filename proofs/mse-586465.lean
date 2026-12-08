import OMAStatements.S_mse_586465
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_586465.main := by
  intro a b ha hb hab
  have h1 := Real.geom_mean_le_arith_mean2_weighted ha.le hb.le ha.le hb.le hab
  have h2 := Real.geom_mean_le_arith_mean2_weighted hb.le ha.le ha.le hb.le (by linarith)
  have hsq : (a + b) ^ 2 = 1 := by rw [hab]; norm_num
  nlinarith [h1, h2, hsq]
