import Mathlib

/-!
# The center of a real orthogonal group of arbitrary signature

Source: https://mathoverflow.net/questions/32164

For each diagonal real quadratic form with coefficients `+1` or `-1`, a matrix is
central in its orthogonal group exactly when it is the identity or its negative.
These are distinct in positive dimension, and coincide in dimension zero.
-/

namespace OMA.S_mo_32164

def preserves {n : ℕ} (ε : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.transpose * Matrix.diagonal ε * A = Matrix.diagonal ε

theorem main :
    (∀ (n : ℕ) (ε : Fin n → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) →
      ∀ A : Matrix (Fin n) (Fin n) ℝ,
        (preserves ε A ∧ ∀ B, preserves ε B → A * B = B * A) ↔ A = 1 ∨ A = -1) ∧
    (∀ n : ℕ, (1 : Matrix (Fin n) (Fin n) ℝ) ≠ -1 ↔ 0 < n) := by
  sorry

end OMA.S_mo_32164
