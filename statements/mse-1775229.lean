import Mathlib

/-!
# If A² = I, every vector is uniquely x + y with Ax = x and Ay = −y

The question, part (b): `A` is a real symmetric `n × n` matrix with `A ≠ ±I` and `A² = I`; prove that every vector `z` has a unique decomposition `z = x + y` with `Ax = x` and `Ay = −y`. Only `A² = I` is used, so the symmetry and `A ≠ ±I` hypotheses are dropped (part (a) is not formalized). Take `x = (z + Az)/2`, `y = (z − Az)/2`; conversely `Az = x − y` forces these values.

Source: https://math.stackexchange.com/questions/1775229
-/

namespace OMA.S_mse_1775229

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A * A = 1 → ∀ z : Fin n → ℝ, ∃ x y : Fin n → ℝ, (A.mulVec x = x ∧ A.mulVec y = -y ∧ x + y = z) ∧ ∀ x' y' : Fin n → ℝ, A.mulVec x' = x' → A.mulVec y' = -y' → x' + y' = z → x' = x ∧ y' = y := by
  sorry

end OMA.S_mse_1775229
