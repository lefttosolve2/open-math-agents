import OMAStatements.S_mo_255022
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_255022.main := by
  intro p q x y z h1 h2
  refine ⟨?_, by ring⟩
  unfold OMA.S_mo_255022.S
  have e : p + q*y*x - x = p+q*x*y-x := by ring
  have e2 : p + q*y*x - y = p+q*x*y-y := by ring
  rw [e, e2]
  field_simp
