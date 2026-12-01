import OMAStatements.S_mo_235418
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_235418.main := by
  intro R S A _ _ _ _ _ _ _ _ _ _ hRS hSA algRS algSA
  exact Algebra.IsAlgebraic.trans (R := R) (S := S) (A := A)
