import OMAStatements.S_mse_1115748
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1115748.main := by
  intro u v w
  first | exact LinearMap.map_add₂ _ _ _ _ | (ext i; fin_cases i <;> simp [cross_apply] <;> ring)
