import Mathlib

/-!
# a₀ = 1, a₁ = 2, a₂ = 3, aₙ = aₙ₋₁ + aₙ₋₂ + 2aₙ₋₃ gives aₙ < 2ⁿ for n ≥ 2

The question: with `aᵢ = i + 1` for `0 ≤ i ≤ 2` and `aᵢ = aᵢ₋₁ + aᵢ₋₂ + 2aᵢ₋₃` for `i > 2`, prove `aₙ < 2ⁿ` for every `n ≥ 2`. Strong induction on `aₙ ≤ 2ⁿ`, strict for `n ≥ 2`: `aₙ < 2ⁿ⁻¹ + 2ⁿ⁻² + 2·2ⁿ⁻³ = 2ⁿ`.

Source: https://math.stackexchange.com/questions/3021103
-/

namespace OMA.S_mse_3021103

theorem main : ∀ a : ℕ → ℕ, a 0 = 1 → a 1 = 2 → a 2 = 3 → (∀ i, 3 ≤ i → a i = a (i - 1) + a (i - 2) + 2 * a (i - 3)) → ∀ n, 2 ≤ n → a n < 2 ^ n := by
  sorry

end OMA.S_mse_3021103
