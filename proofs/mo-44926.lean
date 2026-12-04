import OMAStatements.S_mo_44926
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_44926.main := by
  intro n A hA
  have h := hA.det_mul_star_det
  rw [Fintype.card_fin] at h
  exact h
