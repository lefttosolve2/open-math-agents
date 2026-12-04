import OMAStatements.S_mo_430668
import Mathlib

open CategoryTheory CategoryTheory.Limits Polynomial Matrix MvPolynomial
open scoped BigOperators TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_430668.main := by
  intro K _
  constructor
  · intro a b c d ha hac had
    constructor
    · field_simp [ha]
      grind
    · field_simp [ha]
      grind
  · intro a t
    constructor
    · ring
    constructor
    · ring
    · ring
