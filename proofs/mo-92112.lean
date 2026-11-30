import OMAStatements.S_mo_92112
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_92112.main := by
  intro p hp x y s t hxy hst h
  haveI := Fact.mk hp
  subst hst
  have h2 : s * (x - y) = 0 := by rw [mul_sub, h, sub_self]
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact ⟨h3, h3⟩
  · exact absurd (sub_eq_zero.1 h3) hxy
