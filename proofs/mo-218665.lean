import OMAStatements.S_mo_218665
import Mathlib

open OMA.S_mo_218665

/-!
Direct computation: the (0,2) entry of L^2 is a * b, which is positive, and every row
of L sums to zero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_218665.main := by
  intro a b ha hb
  have h : (L a b * L a b) 0 2 = a * b := by
    simp [L, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨h, h ▸ mul_pos ha hb, ?_⟩
  intro i
  fin_cases i <;> simp [L, Fin.sum_univ_three]
