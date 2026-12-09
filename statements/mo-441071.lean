import Mathlib

theorem main (K : Type) [Field K] [IsAlgClosed K] (n : ℕ) (hn : 0 < n) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module K V)
      (_ : Module (FreeAlgebra K (Fin 2)) V)
      (_ : IsScalarTower K (FreeAlgebra K (Fin 2)) V),
      Module.finrank K V = n ∧ FiniteDimensional K V ∧
        IsSimpleModule (FreeAlgebra K (Fin 2)) V := by sorry