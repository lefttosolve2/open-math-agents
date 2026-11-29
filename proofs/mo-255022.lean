import OMAStatements.S_mo_255022
import Mathlib

open OMA.S_mo_255022 in
theorem OMA.solution : type_of% @OMA.S_mo_255022.main := by
  intro p q x y z h1 h2
  refine ⟨?_, by ring⟩
  unfold S
  have h3 : p + q * y * x - x ≠ 0 := by
    rw [show p + q * y * x - x = p + q * x * y - x by ring]
    exact h2
  have h4 : p + q * y * x - y ≠ 0 := by
    rw [show p + q * y * x - y = p + q * x * y - y by ring]
    exact h1
  field_simp <;> ring
