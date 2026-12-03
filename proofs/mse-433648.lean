import OMAStatements.S_mse_433648
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_433648.main := by
  intro x y
  constructor
  · intro h
    exact ⟨(x - 45) / 217, by omega, by omega⟩
  · rintro ⟨t, rfl, rfl⟩
    ring
