import Mathlib

/-!
# MO 264738: Analytic solvability of `A x + b + C x^{∘ -1} = 0`

Source: https://mathoverflow.net/questions/264738

Formalizes MathOverflow 264738 (Daniel Turizo): given a real vector equation
  `A x + b + C x^{∘ -1} = 0`,
where `A` is an `n × n` matrix, `C = diag(c)` is a diagonal `n × n` matrix, `b ∈ ℝ^n`, and
`x^{∘ -1}` is the entrywise (Hadamard) inverse of `x ∈ (ℝ \ {0})^n`, can the equation be solved
analytically (by radicals over the coefficient field), even under the author's extra assumptions
that `A` and `C` have non-negative entries and are invertible?

We state the affirmative claim over rational coefficients `(A, b, c)`: every solvable system of
this form with `A` non-negative and invertible and `C = diag(c)` positive diagonal admits a real
solution whose coordinates lie in `solvableByRad ℚ ℝ`.
-/

namespace OMA.S_mo_264738

/-- A vector `x : Fin n → ℝ` with all nonzero entries solving `A x + b + diag(c) x^{∘ -1} = 0`. -/
def IsSolution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (b c : Fin n → ℚ)
    (x : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, x i ≠ 0) ∧
    (A.map (algebraMap ℚ ℝ)).mulVec x + (fun i => (b i : ℝ)) +
      (Matrix.diagonal (fun i => (c i : ℝ))).mulVec (fun i => (x i)⁻¹) = 0

/-- Affirmative analytic-solvability claim for `A x + b + C x^{∘ -1} = 0` under the non-negativity
and invertibility hypotheses of MO 264738. -/
theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) (b c : Fin n → ℚ),
      (∀ i j : Fin n, 0 ≤ A i j) →
      A.det ≠ 0 →
      (∀ i : Fin n, 0 < c i) →
      (∃ x : Fin n → ℝ, IsSolution A b c x) →
      ∃ x : Fin n → ℝ, IsSolution A b c x ∧ ∀ i : Fin n, x i ∈ solvableByRad ℚ ℝ := by
  sorry

end OMA.S_mo_264738
