import OMAStatements.S_mse_22195
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_22195.main := by
  intro n K _ A hn h hu
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h2 := hu.pow 2
  rw [h] at h2
  exact not_isUnit_zero h2
