import OMAStatements.S_mse_1139753
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1139753.main := by
  intro hall
  obtain ⟨x, hx⟩ := hall (Multiplicative ℤ) (Multiplicative.ofAdd 1)
  have h1 : Multiplicative.toAdd (x * x) = 1 := by rw [hx, toAdd_ofAdd]
  rw [toAdd_mul] at h1
  omega
