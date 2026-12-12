import OMAStatements.S_mse_2967331
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2967331.main := by
  rintro ⟨f, g, h⟩
  have h0 := congrArg (Polynomial.eval 0) h
  simp at h0 <;> omega
