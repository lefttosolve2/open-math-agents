import OMAStatements.S_mo_72801
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_72801.main := by
  intro x₁ x₂ y₁ y₂ h h'
  have h12 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr h
  have h21 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  refine ⟨?_, ?_, ?_, ?_, sub_ne_zero.mpr h'⟩ <;> field_simp <;> ring
