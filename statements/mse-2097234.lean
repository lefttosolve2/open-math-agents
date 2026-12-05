import Mathlib

/-!
# n and n^2 - n + 1 are coprime

The question asks to prove that `n` and `n² − n + 1` are coprime for `n ≥ 1`.

Source: https://math.stackexchange.com/questions/2097234
-/

namespace OMA.S_mse_2097234

theorem main : ∀ n : ℕ, 1 ≤ n → Nat.Coprime n (n ^ 2 - n + 1) := by
  sorry

end OMA.S_mse_2097234
