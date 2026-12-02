import OMAStatements.S_mo_77434
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_77434.main := by
  intro a d b e f g x y z w c s u v hleft hright h₁ h₂
  simp only [h₁, h₂, OMA.S_mo_77434.crossBlock]
  linear_combination (2*(c^2+s^2)*(x^2+y^2+z^2+w^2)) * hright + 2*(x^2+y^2+z^2+w^2) * hleft
