import OMAStatements.S_mo_360868

/-!
Certificate: `s₀ = 15/16 = (3/4)² + (1/2)² + (1/4)² + (1/4)²`, `s₁ = (y + 1/4)²`,
`s₂ = (y - 3/4)²`, `s₃ = (y - 1/4)²`, where `x = X 0` and `y = X 1`.
-/

open MvPolynomial OMA.S_mo_360868 in
theorem OMA.solution : type_of% @OMA.S_mo_360868.main := by
  refine ⟨C (15 / 16), (X 1 + C (1 / 4)) ^ 2, (X 1 - C (3 / 4)) ^ 2, (X 1 - C (1 / 4)) ^ 2,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨4, ![C (3 / 4), C (1 / 2), C (1 / 4), C (1 / 4)], ?_⟩
    apply MvPolynomial.funext
    intro x
    simp [Fin.sum_univ_four]
    norm_num
  · exact ⟨1, ![X 1 + C (1 / 4)], by simp⟩
  · exact ⟨1, ![X 1 - C (3 / 4)], by simp⟩
  · exact ⟨1, ![X 1 - C (1 / 4)], by simp⟩
  · apply MvPolynomial.funext
    intro x
    simp
    ring
