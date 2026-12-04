import OMAStatements.S_mse_784076
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_784076.main := by
  intro n A h
  have hN : IsNilpotent (A + 1) := ⟨4, h⟩
  have hu := hN.isUnit_one_sub
  have e : A = -(1 - (A + 1)) := by abel
  rw [e]
  exact hu.neg
