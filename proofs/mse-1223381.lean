import OMAStatements.S_mse_1223381
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1223381.main := by
  intro a b x y ha hb hab hx hy
  exact Real.geom_mean_le_arith_mean2_weighted ha hb hx.le hy.le hab
