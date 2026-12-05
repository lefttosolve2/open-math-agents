import OMAStatements.S_mo_86542
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_86542.main := by
  intro E _ _ s h1 h2
  exact h1.extremePoints_nonempty h2
