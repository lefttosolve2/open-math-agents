import OMAStatements.S_mse_1016534
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1016534.main := by
  intro x y p hp hp1
  first
    | exact Real.rpow_add_le_add_rpow (abs_nonneg x) (abs_nonneg y) hp.le hp1
    | exact Real.add_rpow_le_rpow_add (abs_nonneg x) (abs_nonneg y) hp.le hp1
