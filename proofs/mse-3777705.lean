import OMAStatements.S_mse_3777705
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3777705.main := by
  intro X f h y
  exact ⟨f y, h y⟩
