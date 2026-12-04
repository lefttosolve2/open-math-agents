import OMAStatements.S_mo_281476
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_281476.main := by
  intro E _ _ _ x
  rw [Submodule.starProjection_bot, Submodule.starProjection_top]
  simp
