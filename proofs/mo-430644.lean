import OMAStatements.S_mo_430644
import Mathlib

/-!
Expand the 3x3 determinant with `Matrix.det_fin_three`: the determinant of a sum of two rank-one
matrices is identically zero as a polynomial in the twelve entries, which `ring` checks.
-/

theorem OMA.solution : type_of% @OMA.S_mo_430644.main := by
  intro R _ a b c d
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  ring
