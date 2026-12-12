import Mathlib

/-!
# An odd n > 1 divides some 2^i - 1 with i < n

The question asks to show that if `n > 1` is odd then `n` divides an element of `{2^1 - 1, 2^2 - 1, ..., 2^(n-1) - 1}`.
Formalized here: for odd `n > 1` there is `i` with `1 ≤ i < n` and `n ∣ 2 ^ i - 1`.

Source: https://math.stackexchange.com/questions/2457510
-/

namespace OMA.S_mse_2457510

theorem main : ∀ n : ℕ, 1 < n → Odd n → ∃ i : ℕ, 1 ≤ i ∧ i < n ∧ n ∣ 2 ^ i - 1 := by
  sorry

end OMA.S_mse_2457510
