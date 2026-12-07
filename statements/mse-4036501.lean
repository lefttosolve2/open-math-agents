import Mathlib

/-!
# If P² = P, then (I + P)⁻¹ = I − P/2

The question: `P` is a matrix with `P² = P`; show `(I + P)⁻¹ = I − P/2`. Over the reals, `(I + P)(I − P/2) = I − P/2 + P − P²/2 = I`.

Source: https://math.stackexchange.com/questions/4036501
-/

namespace OMA.S_mse_4036501

theorem main : ∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ), P * P = P → (1 + P)⁻¹ = 1 - (1 / 2 : ℝ) • P := by
  sorry

end OMA.S_mse_4036501
