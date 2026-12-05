import OMAStatements.S_mo_362373
import Mathlib

open scoped Kronecker

theorem OMA.solution : type_of% @OMA.S_mo_362373.main := by
  intro K _ m n A A' B B' a b ha hb
  constructor
  · exact Matrix.mul_kronecker_mul A A' B B'
  · refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    ext i j
    change (a * A i.1 j.1) * (b * B i.2 j.2) = (a * b) * (A i.1 j.1 * B i.2 j.2)
    ring
