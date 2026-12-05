import OMAStatements.S_mo_224874
import Mathlib

/-!
This is the Euclidean recursion step, available in core as `Nat.gcd_rec`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_224874.main := by
  intro m n
  exact Nat.gcd_rec m n
