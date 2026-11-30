import OMAStatements.S_mo_360868
import Mathlib

open MvPolynomial OMA.S_mo_360868

/-- With `d = X₀ - X₁` and `u = 1 - X₀ - X₁`:
`1 - d² = (1-d)² X₀ + (1+d)² X₁ + ((1-d)² + (1+d)²)/2 · u`, and
`X₀X₁ + 1 = 3/4 + (X₀+X₁)²/4 + (1 - d²)/4`. -/
theorem OMA.solution : type_of% @OMA.S_mo_360868.main := by
  let g0 : Fin 4 → MvPolynomial (Fin 2) ℝ :=
    ![C (1/2), C (1/2), C (1/2), C (1/2) * (X 0 + X 1)]
  let g1 : Fin 1 → MvPolynomial (Fin 2) ℝ := ![C (1/2) * (1 - X 0 + X 1)]
  let g2 : Fin 1 → MvPolynomial (Fin 2) ℝ := ![C (1/2) * (1 + X 0 - X 1)]
  let g3 : Fin 4 → MvPolynomial (Fin 2) ℝ :=
    ![C (1/4) * (1 - X 0 + X 1), C (1/4) * (1 - X 0 + X 1),
      C (1/4) * (1 + X 0 - X 1), C (1/4) * (1 + X 0 - X 1)]
  refine ⟨∑ i, g0 i ^ 2, ∑ i, g1 i ^ 2, ∑ i, g2 i ^ 2, ∑ i, g3 i ^ 2,
    ⟨4, g0, rfl⟩, ⟨1, g1, rfl⟩, ⟨1, g2, rfl⟩, ⟨4, g3, rfl⟩, ?_⟩
  apply MvPolynomial.funext
  intro x
  simp [g0, g1, g2, g3, Fin.sum_univ_succ]
  ring
