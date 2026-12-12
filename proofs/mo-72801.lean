import OMAStatements.S_mo_72801
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_72801.main := by
  intro x₁ x₂ y₁ y₂ h12 h1y
  have a : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr h12
  have b : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
  refine ⟨?_, ?_, ?_, ?_, sub_ne_zero.mpr h1y⟩
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
