import Mathlib

/-!
# 6 ∣ 7ⁿ − 1 and 8 ∣ (7ⁿ − 1)/6 + (7ⁿ⁺¹ − 1)/6 − 1

The question asks to prove that `6 ∣ 7ⁿ − 1` for every natural number `n`, and that `8` divides `(7ⁿ − 1)/6 + (7ⁿ⁺¹ − 1)/6 − 1`.
Formalized here over ℕ for every `n`; the divisions are exact because of the first part.

Source: https://math.stackexchange.com/questions/2442370
-/

namespace OMA.S_mse_2442370

theorem main : ∀ n : ℕ, 6 ∣ 7 ^ n - 1 ∧ 8 ∣ (7 ^ n - 1) / 6 + (7 ^ (n + 1) - 1) / 6 - 1 := by
  sorry

end OMA.S_mse_2442370
