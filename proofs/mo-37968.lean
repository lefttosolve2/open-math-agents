import OMAStatements.S_mo_37968
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_37968.main := by
  intro E _ _ x y z
  rw [dist_smul₀, dist_add_left]
  norm_num
  ring
