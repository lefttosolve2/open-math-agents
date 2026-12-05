import OMAStatements.S_mse_3118
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3118.main := by
  intro a m h1 h2
  exact IsCoprime.mul_dvd ⟨-1, 1, by ring⟩ h1 h2
