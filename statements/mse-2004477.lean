import Mathlib

/-!
# n divides 1^n + 2^n + ⋯ + (n−1)^n for odd n

The question asks to prove that `1^n + 2^n + ⋯ + (n−1)^n` is divisible by `n` if `n` is odd.
Formalized here for every odd natural `n`, with the sum over `k ∈ Ico 1 n`.

Source: https://math.stackexchange.com/questions/2004477
-/

namespace OMA.S_mse_2004477

theorem main : ∀ n : ℕ, Odd n → n ∣ ∑ k ∈ Finset.Ico 1 n, k ^ n := by
  sorry

end OMA.S_mse_2004477
