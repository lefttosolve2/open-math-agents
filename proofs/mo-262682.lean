import OMAStatements.S_mo_262682
import Mathlib

/-!
This is Fermat's descent theorem, available in Mathlib as `not_fermat_42`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_262682.main := by
  intro x y z hx hy
  exact not_fermat_42 hx hy
