import Mathlib

namespace OMA.S_mo_373345

open MeasureTheory

/-- Elementwise integral of a matrix-valued function weighted by `u : (Fin d → ℝ) → ℝ`. -/
noncomputable def weightedMatrixIntegral {n d : ℕ}
    (S : (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℝ) (u : (Fin d → ℝ) → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ x, u x * S x i j

/--
MathOverflow 373345: Let `S : ℝ^d → Sym_n(ℝ)` (`n ≥ 1`) have integrable entries `S_{ij} ∈ L¹(ℝ^d)`.
Then the minimum eigenvalue of `∫ u S` is `≤ 0` (i.e., `∫ u S` is not strictly positive definite)
for every `u ∈ L^∞(ℝ^d, ℝ)` if and only if there exists a nonzero positive semidefinite matrix
`P ∈ Sym_n(ℝ)` such that `tr(P S(x)) = 0` for almost every `x ∈ ℝ^d`.
-/
theorem main :
    ∀ (n d : ℕ), 0 < n →
    ∀ (S : (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℝ),
      (∀ x, (S x).IsSymm) →
      (∀ i j, Integrable (fun x => S x i j) volume) →
      ((∀ u : (Fin d → ℝ) → ℝ,
          AEStronglyMeasurable u volume →
          (∃ C : ℝ, ∀ᵐ x, |u x| ≤ C) →
          ∃ v : Fin n → ℝ, v ≠ 0 ∧ dotProduct v ((weightedMatrixIntegral S u).mulVec v) ≤ 0) ↔
        ∃ P : Matrix (Fin n) (Fin n) ℝ,
          P.PosSemidef ∧ P ≠ 0 ∧ ∀ᵐ x, (P * S x).trace = 0) := by
  sorry

end OMA.S_mo_373345
