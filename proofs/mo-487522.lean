import OMAStatements.S_mo_487522
import Mathlib

/-! `(1728 - 1729)⁻¹ = (-1)⁻¹ = -1`, an algebraic integer. -/

open OMA.S_mo_487522

theorem OMA.solution : type_of% @OMA.S_mo_487522.main := by
  have h : ((1728 : ℂ) - 1729)⁻¹ = -1 := by norm_num
  rw [h]
  exact isIntegral_one.neg
