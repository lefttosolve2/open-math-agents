import OMAStatements.S_mo_217567
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_217567.main := by
  intro x h0 h1
  have h2 : (1-x) ≠ 0 := by linarith
  have h3 : x ≠ 0 := by linarith
  constructor
  · simp only [OMA.S_mo_217567.g]; ring_nf
  · simp only [OMA.S_mo_217567.g]; field_simp; ring
