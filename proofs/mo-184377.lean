import OMAStatements.S_mo_184377
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_184377.main := by
  intro n A Z H P h0 hrec k
  induction k with
  | zero => exact h0
  | succ k ih =>
    rw [hrec k, ih]
    simp
