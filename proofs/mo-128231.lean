import OMAStatements.S_mo_128231
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_128231.main := by
  intro X _ φ I c h1 h2 h3 x y h
  apply le_antisymm (h1 x y)
  have h4 := h3 (φ x) (φ y)
  rw [h2, h2, add_sub_add_right_eq_sub, h] at h4
  exact h4
