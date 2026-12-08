import Mathlib

/-!
# The least number starting with 1 that triples when the 1 moves to the end is 142857

The question: a positive integer begins with the digit `1`; moving this `1` to the end triples the number. Find the smallest such number. It is `142857`. A number with leading digit `1` and `k` further digits is `N = 10ᵏ + m` with `m < 10ᵏ`; moving the `1` to the end gives `10m + 1`. From `3N = 10m + 1` one gets `7N + 1 = 10ᵏ⁺¹`; no `k < 5` works, and `k ≥ 5` gives `N ≥ (10⁶ − 1)/7 = 142857`.

Source: https://math.stackexchange.com/questions/1327000
-/

namespace OMA.S_mse_1327000

theorem main : IsLeast {N : ℕ | ∃ k m : ℕ, m < 10 ^ k ∧ N = 10 ^ k + m ∧ 3 * N = 10 * m + 1} 142857 := by
  sorry

end OMA.S_mse_1327000
