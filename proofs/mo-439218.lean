import OMAStatements.S_mo_439218
import Mathlib

open OMA.S_mo_439218

theorem OMA.solution : type_of% @OMA.S_mo_439218.main := by
  intro c₀ c₁ c₂ a ω t
  rw [Real.cos_two_mul]
  ring
