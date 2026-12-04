import OMAStatements.S_mo_357098
import Mathlib

-- Product of a Gauss sum with the Gauss sum of the inverse characters:
-- Mathlib's gaussSum_mul_gaussSum_eq_card.

theorem OMA.solution : type_of% @OMA.S_mo_357098.main := by
  intro F _ _ χ ψ hχ hψ
  exact gaussSum_mul_gaussSum_eq_card hχ hψ
