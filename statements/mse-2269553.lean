import Mathlib

/-!
# A² = I and every eigenvalue of A equal to 1 imply A = I

The question: let `A` be a complex matrix with `A² = I` whose eigenvalues are all `1`; prove `A = I`. Formalized for `n × n` complex matrices, eigenvalues taken of `A` acting on `ℂⁿ`. Since `−1` is not an eigenvalue, `A + I` is invertible, and `(A − I)(A + I) = A² − I = 0` gives `A − I = 0`.

Source: https://math.stackexchange.com/questions/2269553
-/

namespace OMA.S_mse_2269553

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), A * A = 1 → (∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' A) μ → μ = 1) → A = 1 := by
  sorry

end OMA.S_mse_2269553
