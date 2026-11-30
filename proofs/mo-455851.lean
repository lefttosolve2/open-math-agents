import OMAStatements.S_mo_455851
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_455851.main := by
  intro p a b l g c d h
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm a l, mul_comm b l]
