import Mathlib

/-!
# a₁ = a₂ = 1, a_{n+2} = a_{n+1} + aₙ/3ⁿ ⟹ aₙ < 2

The question: let `(aₙ)_{n ≥ 1}` be a real sequence with `a₁ = a₂ = 1` and `a_{n+2} = a_{n+1} + aₙ/3ⁿ` for `n ≥ 1`. Prove that `aₙ < 2` for all `n ≥ 1`. The proof shows by induction that `aₙ ≤ 2` and `a_{n+1} ≤ 2 − 9/3^{n+1}`.

Source: https://math.stackexchange.com/questions/287563
-/

namespace OMA.S_mse_287563

theorem main : ∀ a : ℕ → ℝ, a 1 = 1 → a 2 = 1 → (∀ n, 1 ≤ n → a (n + 2) = a (n + 1) + a n / 3 ^ n) → ∀ n, 1 ≤ n → a n < 2 := by
  sorry

end OMA.S_mse_287563
