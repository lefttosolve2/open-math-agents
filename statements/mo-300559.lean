import Mathlib

/-!
# Nonlinear Perron eigenvectors

Source: https://mathoverflow.net/questions/300559

For the exponent two, a strictly positive real matrix can have three distinct
strictly positive, sum-one solutions to the nonlinear eigenvector equations.
-/

namespace OMA.S_mo_300559

def IsNormalizedEigenvector (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) : Prop :=
  (∀ i, 0 < v i) ∧ (∑ i, v i) = 1 ∧
    ∃ lam : ℝ, 0 < lam ∧ A.mulVec (fun i => v i ^ (2 : ℕ)) = lam • v

theorem main :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 3 → Fin 2 → ℝ),
      (∀ i j, 0 < A i j) ∧ Function.Injective v ∧ ∀ j, IsNormalizedEigenvector A (v j) := by
  sorry

end OMA.S_mo_300559
