import OMAStatements.S_mo_159296
import Mathlib

-- Every natural number is a square times a squarefree number: Nat.sq_mul_squarefree.

theorem OMA.solution : type_of% @OMA.S_mo_159296.main := by
  intro n
  exact Nat.sq_mul_squarefree n
