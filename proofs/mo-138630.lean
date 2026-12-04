import OMAStatements.S_mo_138630
import Mathlib

open CategoryTheory CategoryTheory.Limits Polynomial Matrix MvPolynomial
open scoped BigOperators TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_138630.main := by
  intro u p x hu hu1
  have hu0 : u ≠ 0 := ne_of_gt hu
  have h1u0 : 1 - u ≠ 0 := by linarith
  have hprod : u * (1 - u) ≠ 0 := mul_ne_zero hu0 h1u0
  constructor
  · field_simp [hu0, h1u0, hprod]
    ring
  · field_simp [hu0, h1u0, hprod]
    ring
