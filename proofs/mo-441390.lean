import OMAStatements.S_mo_441390

/-!
# Proof for MathOverflow 441390

Proves `OMA.S_mo_441390.main`: for `2 × 2` real matrices `A, B` of determinant `1`, verifies the
trace identity `tr(AB) + tr(A B⁻¹) = tr(A) tr(B)`, the Cayley–Hamilton identity
`tr(A²) = tr(A)² - 2`, and `B * B⁻¹ = 1` with `B⁻¹` given explicitly by the adjugate.
-/

/-- Proves `OMA.S_mo_441390.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_441390.main := by
  intro a b c d e f g h hdetA hdetB A B Binv
  refine ⟨?_, ?_, ?_⟩
  · simp [A, B, Binv, Matrix.trace, Fin.sum_univ_two]
    ring
  · simp [A, Matrix.trace, Fin.sum_univ_two]
    linear_combination -2 * hdetA
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Binv, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linarith [hdetB]
