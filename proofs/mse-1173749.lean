import OMAStatements.S_mse_1173749
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1173749.main := by
  intro n s hn _ _
  have h3 : Odd (3 ^ s) := Odd.pow (by decide)
  obtain ⟨a, ha⟩ := hn
  obtain ⟨b, hb⟩ := h3
  omega
