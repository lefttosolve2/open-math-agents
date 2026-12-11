import Mathlib

/-!
# Every odd natural number divides 2^n - 1 for some positive n

The question asks: if `m` is an odd natural number, prove that there is a natural number `n` with `m ∣ 2^n - 1`.
Formalized with `n ≥ 1` (for `n = 0` the statement is trivial since `2^0 - 1 = 0`).

Source: https://math.stackexchange.com/questions/1015642
-/

namespace OMA.S_mse_1015642

theorem main : ∀ m : ℕ, Odd m → ∃ n : ℕ, 0 < n ∧ m ∣ 2 ^ n - 1 := by
  sorry

end OMA.S_mse_1015642
