import Mathlib

/-!
# If the divisors of n add up to 72, their reciprocals add up to 72/n

The question: if the divisors `d₁, …, d_k` of a positive integer `n` add up to `72`, find `1/d₁ + ⋯ + 1/d_k`. It is `72/n`: the map `d ↦ n/d` permutes the divisors, so `∑ 1/d = (∑ n/d)/n = (∑ d)/n`.

Source: https://math.stackexchange.com/questions/1330298
-/

namespace OMA.S_mse_1330298

theorem main : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, d = 72 → ∑ d ∈ n.divisors, (1 : ℚ) / d = 72 / n := by
  sorry

end OMA.S_mse_1330298
