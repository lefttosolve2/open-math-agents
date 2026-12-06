import OMAStatements.S_mo_159296
import Mathlib

/-!
Mathlib's Nat.sq_mul_squarefree: every natural number is b^2 * a with a squarefree
(for n = 0 take b = 0, a = 1).
-/

theorem OMA.solution : type_of% @OMA.S_mo_159296.main := by
  intro n
  exact Nat.sq_mul_squarefree n
