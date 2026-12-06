import OMAStatements.S_mo_462876
import Mathlib

/-!
# Positive binary matrix with characteristic polynomial `X (X - 2)` (MathOverflow 462876)

Checks positivity of all entries of `A = !![1, 1; 1, 1]` over `ℚ` by `fin_cases` and
computes its characteristic polynomial using `Matrix.charpoly_fin_two` and `map_ofNat`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_462876.main := by
  refine ⟨?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_462876.A]
  · simp [OMA.S_mo_462876.A, Matrix.charpoly_fin_two, Matrix.trace, Matrix.det_fin_two]
    simp only [map_ofNat]
    ring
