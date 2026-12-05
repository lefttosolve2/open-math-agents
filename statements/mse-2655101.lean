import Mathlib

/-!
# If n is coprime to 10, some repunit is divisible by n

The question asks to prove that if `n` is divisible by neither 2 nor 5, then some number consisting only of ones is divisible by `n`.
The number written with `k` ones is `(10^k - 1) / 9`; the statement asks for `k ≥ 1`.

Source: https://math.stackexchange.com/questions/2655101
-/

namespace OMA.S_mse_2655101

theorem main : ∀ n : ℕ, ¬ 2 ∣ n → ¬ 5 ∣ n → ∃ k : ℕ, 0 < k ∧ n ∣ (10 ^ k - 1) / 9 := by
  sorry

end OMA.S_mse_2655101
