import OMAStatements.S_mse_1169835
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1169835.main := by
  intro K V W _ _ _ _ _ T
  exact LinearMap.range_dualMap_eq_dualAnnihilator_ker T
