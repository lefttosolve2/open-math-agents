import Mathlib

/-!
# N = (d_1 + ⋯ + d_n)/(1/d_1 + ⋯ + 1/d_n) over the divisors of N

The question asks to prove that `N = (d_1 + d_2 + ⋯ + d_n)/(1/d_1 + 1/d_2 + ⋯ + 1/d_n)`, where `N` is a positive integer and `d_1, …, d_n` are its divisors.

Source: https://math.stackexchange.com/questions/1524445
-/

namespace OMA.S_mse_1524445

theorem main : ∀ N : ℕ, 0 < N → (∑ d ∈ N.divisors, (d : ℚ)) / (∑ d ∈ N.divisors, 1 / (d : ℚ)) = N := by
  sorry

end OMA.S_mse_1524445
