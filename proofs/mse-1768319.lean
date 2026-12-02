import OMAStatements.S_mse_1768319
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1768319.main := by
  intro u v hu hv
  obtain ⟨a1, a2⟩ := abs_lt.mp hu
  obtain ⟨b1, b2⟩ := abs_lt.mp hv
  rw [abs_lt]
  constructor <;> linarith
