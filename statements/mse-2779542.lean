import Mathlib

/-!
# L_n^2 = L_(n+1) L_(n-1) + 5(-1)^n for Lucas numbers

The question asks to show that `L_n^2 = L_(n+1) L_(n-1) + 5(-1)^n` for all `n ≥ 1`, where `L_n` is the `n`-th Lucas number (`L_0 = 2`, `L_1 = 1`, `L_(n+2) = L_(n+1) + L_n`). The question asks for a proof without induction; the formal statement records only the identity.

Source: https://math.stackexchange.com/questions/2779542
-/

namespace OMA.S_mse_2779542

theorem main : ∀ L : ℕ → ℤ, L 0 = 2 → L 1 = 1 → (∀ n, L (n + 2) = L (n + 1) + L n) → ∀ n : ℕ, 1 ≤ n → L n ^ 2 = L (n + 1) * L (n - 1) + 5 * (-1) ^ n := by
  sorry

end OMA.S_mse_2779542
