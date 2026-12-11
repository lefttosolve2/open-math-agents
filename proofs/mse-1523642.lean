import OMAStatements.S_mse_1523642
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1523642.main := by
  intro ι _ F hc hU
  exact nonempty_interior_of_iUnion_of_closed hc hU
