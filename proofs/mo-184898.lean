import OMAStatements.S_mo_184898
import Mathlib

open CategoryTheory CategoryTheory.Limits Polynomial Matrix MvPolynomial
open scoped BigOperators TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_184898.main := by
  intro a b
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨-x, ?_⟩
    grind
  · rintro ⟨c, rfl⟩
    refine ⟨-c, ?_⟩
    ring
