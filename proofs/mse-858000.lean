import OMAStatements.S_mse_858000
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_858000.main := by
  rintro a b ⟨x, y, z, rfl⟩ ⟨p, q, r, rfl⟩
  exact ⟨x * p + y * r + z * q, x * q + y * p + z * r, x * r + y * q + z * p, by ring⟩
