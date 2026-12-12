import Mathlib

/-!
# n(n-1) < 3^n for all n >= 2

The question asks to prove by induction that `n(n-1) < 3ⁿ` for all `n ≥ 2`.
Formalized here over `ℕ` (where `n - 1` is ordinary subtraction since `n ≥ 2`).

Source: https://math.stackexchange.com/questions/1136278
-/

namespace OMA.S_mse_1136278

theorem main : ∀ n : ℕ, 2 ≤ n → n * (n - 1) < 3 ^ n := by
  sorry

end OMA.S_mse_1136278
