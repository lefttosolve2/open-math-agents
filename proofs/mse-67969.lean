import OMAStatements.S_mse_67969
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_67969.main := by
  intro x y
  constructor
  · intro h
    exact ⟨(x - 12) / 23, by omega, by omega⟩
  · rintro ⟨t, rfl, rfl⟩
    ring
