import OMAStatements.S_mo_92112
import Mathlib

-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_92112.main := by
  intro p hp x y s t hxy hs hst
  haveI := Fact.mk hp
  subst hs
  have h : s * (x - y) = 0 := by rw [mul_sub]; exact sub_eq_zero.mpr hst
  rcases mul_eq_zero.mp h with h | h
  · exact ⟨h, h⟩
  · exact absurd (sub_eq_zero.mp h) hxy
