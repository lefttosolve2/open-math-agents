import Mathlib

/-!
# 3 ∣ 2^{2^k} + 5, and 7 ∣ 2^{2^k} + 3 for odd k

The question asks to show that for positive integers `k`, `3 ∣ 2^{2^k} + 5`, and `7 ∣ 2^{2^k} + 3` for all odd `k`.
Formalized here for natural `k ≥ 1`.

Source: https://math.stackexchange.com/questions/1156440
-/

namespace OMA.S_mse_1156440

theorem main : ∀ k : ℕ, 1 ≤ k → 3 ∣ 2 ^ 2 ^ k + 5 ∧ (Odd k → 7 ∣ 2 ^ 2 ^ k + 3) := by
  sorry

end OMA.S_mse_1156440
