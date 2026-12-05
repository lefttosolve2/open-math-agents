import Mathlib

/-!
# Infinitely many n make both 6n - 1 and 6n + 1 composite

The question asks to prove that there are infinitely many `n ∈ ℕ` such that `6n - 1` and `6n + 1` are both composite. For `n ≥ 1` both numbers exceed 1, so composite means not prime. The witnesses are `n = 35m + 1` with `m ≥ 1`: then `5 ∣ 6n - 1` and `7 ∣ 6n + 1`.

Source: https://math.stackexchange.com/questions/1552296
-/

namespace OMA.S_mse_1552296

theorem main : Set.Infinite {n : ℕ | 1 ≤ n ∧ ¬ Nat.Prime (6 * n - 1) ∧ ¬ Nat.Prime (6 * n + 1)} := by
  sorry

end OMA.S_mse_1552296
