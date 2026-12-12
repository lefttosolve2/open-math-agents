import OMAStatements.S_mse_1719001
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1719001.main := by
  intro x hx ⟨k, hk⟩
  have h1 : x < k := by nlinarith
  have h2 : x + 1 ≤ k := h1
  nlinarith
