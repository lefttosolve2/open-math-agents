import Mathlib

/-!
# All natural n with n + 1 ∣ n^2 + 1

The question asks to find all natural numbers `n` such that `n + 1 ∣ n^2 + 1`. Natural numbers are taken to include `0`; the answer is `n = 0` or `n = 1`, since `n^2 + 1 = (n + 1)(n - 1) + 2`.

Source: https://math.stackexchange.com/questions/804846
-/

namespace OMA.S_mse_804846

theorem main : ∀ n : ℕ, n + 1 ∣ n ^ 2 + 1 ↔ n = 0 ∨ n = 1 := by
  sorry

end OMA.S_mse_804846
