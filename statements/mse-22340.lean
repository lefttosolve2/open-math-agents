import Mathlib

/-!
# 7 divides 15^n + 6

The question asks: to prove by induction that `7 ∣ 15^n + 6`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/22340
-/

namespace OMA.S_mse_22340

theorem main : ∀ n : ℕ, 1 ≤ n → 7 ∣ 15 ^ n + 6 := by
  sorry

end OMA.S_mse_22340
