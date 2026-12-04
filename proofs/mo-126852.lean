import OMAStatements.S_mo_126852
import Mathlib
set_option maxHeartbeats 1200000 in

theorem OMA.solution : type_of% @OMA.S_mo_126852.main := by
  intros
  field_simp
  ring
