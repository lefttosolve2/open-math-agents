import Mathlib

/-!
# Each of 100! + 1, ..., 100! + 100 is composite

The question asks to show that each number `100! + k` for `k = 1, ..., 100` is composite. Formalized as: none of them is prime (each exceeds `1`). For `k = 1` Wilson's theorem gives `101 ∣ 100! + 1`.

Source: https://math.stackexchange.com/questions/3100189
-/

namespace OMA.S_mse_3100189

theorem main : ∀ k : ℕ, 1 ≤ k → k ≤ 100 → ¬ (Nat.factorial 100 + k).Prime := by
  sorry

end OMA.S_mse_3100189
