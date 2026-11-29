import Mathlib

open scoped Matrix

namespace OMA.S_mo_347601

/-- The polynomial in the question. -/
noncomputable def value {n : ℕ} (a b : Fin n → ℝ) (x t : ℝ) : ℝ :=
  ∑ i, (b i - a i / x - t) * ∏ j ∈ Finset.univ.erase i, (b j - t)

/-- The roots of the stated polynomial are obtained by diagonalizing a
real symmetric matrix: the diagonal of the beta parameters, perturbed
by a rank-one matrix built from the square roots of the alpha parameters.
The identity holds also at poles of the rational reformulation. -/
theorem main : ∀ (n : ℕ) (a b : Fin n → ℝ) (x : ℝ), 0 < n →
    (∀ i, 0 < a i) → (∀ i, 0 < b i) → 0 < x →
    ∀ t : ℝ,
      let w := fun i => Real.sqrt (a i)
      let D := Matrix.diagonal b - (1 / ((n : ℝ) * x)) • Matrix.vecMulVec w w
      value a b x t = (n : ℝ) * (D - t • (1 : Matrix (Fin n) (Fin n) ℝ)).det := by
  sorry

end OMA.S_mo_347601
