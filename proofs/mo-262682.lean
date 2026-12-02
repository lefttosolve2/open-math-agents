import OMAStatements.S_mo_262682
import Mathlib

/-!
A direct application of the corresponding Mathlib theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_262682.main := by
  exact fun _ _ _ hx hy => not_fermat_42 hx hy
