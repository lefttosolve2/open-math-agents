import OMAStatements.S_mse_4668507
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4668507.main := by
  intro a b h
  rw [Int.even_add] at h ⊢
  simpa [Int.even_pow] using h
