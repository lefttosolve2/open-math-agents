import Mathlib

/-!
# 2^(n+1) divides k^(2^n) - 1 for odd k

The question asks to prove that `2^{n+1} ∣ k^{2^n} - 1` for an odd number `k` and `n ∈ ℕ`.
Formalized here for odd integers `k` and every natural `n`.

Source: https://math.stackexchange.com/questions/362925
-/

namespace OMA.S_mse_362925

theorem main : ∀ (k : ℤ) (n : ℕ), Odd k → (2 : ℤ) ^ (n + 1) ∣ k ^ (2 ^ n) - 1 := by
  sorry

end OMA.S_mse_362925
