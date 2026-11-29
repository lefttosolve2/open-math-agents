import OMAStatements.S_mo_194855
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_194855.main := by
  show ∀ x : Equiv.Perm (Fin 3),
    x * x * ((Equiv.swap (1 : Fin 3) 2)⁻¹ * x * Equiv.swap (1 : Fin 3) 2) *
      ((Equiv.swap (1 : Fin 3) 2)⁻¹ * x * Equiv.swap (1 : Fin 3) 2) = 1
  decide
