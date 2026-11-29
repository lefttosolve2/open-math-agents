import Mathlib

/-! Source: https://mathoverflow.net/questions/94078 -/

namespace OMA.S_mo_94078

open scoped Matrix.Norms.Operator NNReal ENNReal

/-- The entrywise squared magnitudes of a complex square matrix. The entries
are viewed in the complex field when taking the spectrum. -/
noncomputable def squaredMagnitudes {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ((‖A i j‖₊ ^ 2 : ℝ≥0) : ℝ)

theorem main : ∀ (n : ℕ) [Nonempty (Fin n)]
    (A D : Matrix (Fin n) (Fin n) ℂ),
    let B := squaredMagnitudes A
    let C := squaredMagnitudes D
    spectralRadius ℂ B ≤
      ((Finset.univ.sup fun i => ∑ j, ‖A i j‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) ∧
    (∀ j, ∑ i, ‖B i j‖₊ = ∑ i, ‖A i j‖₊ ^ 2) ∧
    (∀ j, ∑ i, ‖(B * C) i j‖₊ =
      ∑ k, ‖D k j‖₊ ^ 2 * ∑ i, ‖A i k‖₊ ^ 2) := by sorry

end OMA.S_mo_94078
