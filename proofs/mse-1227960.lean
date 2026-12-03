import OMAStatements.S_mse_1227960
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1227960.main := by
  intro h
  have h1 : (3 : ℤ) ∣ 1 + 1 := h.refl 1
  omega
