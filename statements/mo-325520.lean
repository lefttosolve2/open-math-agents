import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Kronecker

open scoped BigOperators Kronecker ComplexOrder

namespace OMA.S_mo_325520

/-- Partial transpose on the second tensor factor. -/
def partialTranspose {K : Type*} {m n : ℕ} (A : Matrix (Fin m × Fin n) (Fin m × Fin n) K) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) K :=
  fun (i, j) (k, l) => A (i, l) (k, j)

/-- Partial trace over the second tensor factor. -/
def leftMarginal {m n : ℕ} (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  fun i k => ∑ j, A (i, j) (k, j)

/-- Partial trace over the first tensor factor. -/
def rightMarginal {m n : ℕ} (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun j l => ∑ i, A (i, j) (i, l)

/--
The determinant of the partial transpose is invariant under local similarity.
On two qubits, even the global characteristic polynomial together with both
full marginal matrices fails to determine this invariant.

This gives an obstruction to generating the local conjugation invariant
algebra using only the global and marginal characteristic coefficients,
as a partial result toward MathOverflow 325520.
-/
theorem main :
    (∀ (K : Type) [CommRing K] (m n : ℕ) (A : Matrix (Fin m × Fin n) (Fin m × Fin n) K)
      (P R : Matrix (Fin m) (Fin m) K) (Q S : Matrix (Fin n) (Fin n) K),
      P * R = 1 → Q * S = 1 →
      (partialTranspose ((P ⊗ₖ Q) * A * (R ⊗ₖ S))).det = (partialTranspose A).det) ∧
    (∃ A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      A.PosSemidef ∧ B.PosSemidef ∧ A.trace = 1 ∧ B.trace = 1 ∧
      A.charpoly = B.charpoly ∧ leftMarginal A = leftMarginal B ∧
      rightMarginal A = rightMarginal B ∧
      (partialTranspose A).det = -(9 / 6400 : ℂ) ∧
      (partialTranspose B).det = (63 / 160000 : ℂ) ∧
      ¬ (partialTranspose A).PosSemidef ∧ (partialTranspose B).PosSemidef) ∧
    ¬ ∃ f : Polynomial ℂ → Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ → ℂ,
      ∀ A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, A.PosSemidef → A.trace = 1 →
        f A.charpoly (leftMarginal A) (rightMarginal A) = (partialTranspose A).det := by
  sorry

end OMA.S_mo_325520
