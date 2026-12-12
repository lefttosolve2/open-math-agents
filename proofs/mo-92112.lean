import OMAStatements.S_mo_92112
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_92112.main := by
  intro p hp x y s t hxy hst h
  haveI := Fact.mk hp
  subst hst
  have h1 : s * (x - y) = 0 := by rw [mul_sub, h, sub_self]
  rcases mul_eq_zero.mp h1 with h0 | h0
  · exact ⟨h0, h0⟩
  · exact absurd (sub_eq_zero.mp h0) hxy
