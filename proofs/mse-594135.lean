import OMAStatements.S_mse_594135
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_594135.main := by
  intro a b α ha hb hα1 hα2
  exact Real.geom_mean_le_arith_mean2_weighted hα1.le (by linarith) ha.le hb.le (by ring)
