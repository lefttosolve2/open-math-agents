import Mathlib

/-!
# Every positive integer divides a number written as one or more 7s followed by one or more 0s

The question: prove that every positive integer divides a number such as `70, 700, 7770, 77000`, whose decimal representation consists of one or more `7`s followed by one or more `0`s. The number made of `k` sevens followed by `j` zeros is `7 · ((10^k − 1) / 9) · 10^j`. The proof applies the pigeonhole principle to the powers of `10` modulo `9n`.

Source: https://math.stackexchange.com/questions/2463480
-/

namespace OMA.S_mse_2463480

theorem main : ∀ n : ℕ, 0 < n → ∃ k j : ℕ, 0 < k ∧ 0 < j ∧ n ∣ 7 * ((10 ^ k - 1) / 9) * 10 ^ j := by
  sorry

end OMA.S_mse_2463480
