import OMAStatements.S_mo_356257
import Mathlib

/-!
# Determinant patterns of 2×2 matrices (MathOverflow 356257)

Computes both `2 × 2` determinants via `Matrix.det_fin_two` and characterizes
`-a * b ≠ 0` via `neg_ne_zero` and `mul_ne_zero_iff`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_356257.main := by
  intro a b
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.det_fin_two]
  · simp [Matrix.det_fin_two]
  · simp [Matrix.det_fin_two, mul_ne_zero_iff]
