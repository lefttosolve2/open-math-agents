import Mathlib

/-! Source: https://mathoverflow.net/questions/410423 -/

namespace OMA.S_mo_410423

/-- Quantitative approximation with B fixed, in an orthonormal eigenbasis
of B. Each sum is the square of a Frobenius norm. Entries connecting
eigenvalues more than delta apart can be discarded while retaining
Hermiticity. -/
theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℝ) (δ : ℝ),
      A.IsHermitian → 0 < δ →
      let B := Matrix.diagonal (fun i => (b i : ℂ))
      ∃ C : Matrix (Fin n) (Fin n) ℂ, C.IsHermitian ∧
        (∑ i, ∑ j, ‖(C * B - B * C) i j‖ ^ 2) ≤ δ ^ 2 * (∑ i, ∑ j, ‖A i j‖ ^ 2) ∧
        δ ^ 2 * (∑ i, ∑ j, ‖(A - C) i j‖ ^ 2) ≤
          (∑ i, ∑ j, ‖(A * B - B * A) i j‖ ^ 2) := by sorry

end OMA.S_mo_410423
