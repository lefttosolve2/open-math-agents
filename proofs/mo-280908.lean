import OMAStatements.S_mo_280908
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_280908.main := by
  intro a b c d hac hbd had hbc
  have h₁ : a - d ≠ 0 := sub_ne_zero.mpr had
  have h₂ : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have h₃ : b - d ≠ 0 := sub_ne_zero.mpr hbd
  have h₄ : a - c ≠ 0 := sub_ne_zero.mpr hac
  unfold OMA.S_mo_280908.cr
  field_simp [h₁, h₂, h₃, h₄] <;> ring
