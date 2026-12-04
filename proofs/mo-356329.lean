import OMAStatements.S_mo_356329
import Mathlib
set_option maxHeartbeats 1200000 in

theorem OMA.solution : type_of% @OMA.S_mo_356329.main := by
  intros
  constructor <;> nlinarith
