import OMAStatements.S_mo_432995
import Mathlib

open CategoryTheory CategoryTheory.Limits Polynomial Matrix MvPolynomial
open scoped BigOperators TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_432995.main := by
  constructor
  · intro x y hxy hne
    by_contra h
    have hlt : |x| + |y| < 2 := by omega
    have hxabs : |x| ≤ 1 := by grind
    have hyabs : |y| ≤ 1 := by grind
    have hx : -1 ≤ x ∧ x ≤ 1 := (abs_le.mp hxabs)
    have hy : -1 ≤ y ∧ y ≤ 1 := (abs_le.mp hyabs)
    rcases hx with ⟨hxl, hxu⟩
    rcases hy with ⟨hyl, hyu⟩
    grind
  · norm_num
