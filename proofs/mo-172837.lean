import OMAStatements.S_mo_172837
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_172837.main := by
  intro a b d₁ d₂ d₃
  rw [Matrix.det_fin_two]
  change (a + b + d₂) * (b + d₃) - (-b) * (-b) =
    a * b + a * d₃ + b * d₂ + b * d₃ + d₂ * d₃
  ring
