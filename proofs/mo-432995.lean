import OMAStatements.S_mo_432995

/-!
# Proof for MathOverflow 432995

Proves `OMA.S_mo_432995.main`: every nonzero point `(x, y) ∈ ℤ²` with `2 ∣ x + y` has
`ℓ¹` norm `|x| + |y| ≥ 2`, while `(1, 1)` and `(1, -1)` have `ℓ¹` norm `2` and determinant `2`.
-/

/-- Every nonzero point in the checkerboard sublattice has `ℓ¹` norm at least `2`, attained by
`(1, 1)` and `(1, -1)` with determinant `2`. -/
theorem OMA.solution : type_of% @OMA.S_mo_432995.main := by
  refine ⟨fun x y hdiv hne => ?_, by norm_num⟩
  rcases hdiv with ⟨k, hk⟩
  rcases lt_or_ge x 0 with hx | hx <;> rcases lt_or_ge y 0 with hy | hy <;>
    simp only [abs_of_neg, abs_of_nonneg, hx, hy] <;> omega
