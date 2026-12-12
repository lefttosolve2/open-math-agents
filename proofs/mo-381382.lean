import OMAStatements.S_mo_381382
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_381382.main := by
  intro t s ht
  have h1 : (1 + t ^ 2) ≠ 0 := by positivity
  have h2 : (1 + t) ^ 2 ≠ 0 := by positivity
  refine ⟨by field_simp, by field_simp; ring, ?_⟩
  field_simp
  ring
