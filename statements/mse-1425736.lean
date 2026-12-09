import Mathlib

/-!
# a(n) = 5a(n-1) - 6a(n-2), a(1) = 5, a(2) = 13 gives a(n) = 2^n + 3^n

The question asks to prove by induction that the sequence with `a(n) = 5a(n-1) - 6a(n-2)`, `a(1) = 5` and `a(2) = 13` equals `2^n + 3^n`.
Formalized here for an integer sequence `a : ℕ → ℤ`, with the recurrence for `n ≥ 3` and the claim for `n ≥ 1`.

Source: https://math.stackexchange.com/questions/1425736
-/

namespace OMA.S_mse_1425736

theorem main : ∀ a : ℕ → ℤ, a 1 = 5 → a 2 = 13 → (∀ n, 3 ≤ n → a n = 5 * a (n - 1) - 6 * a (n - 2)) → ∀ n, 1 ≤ n → a n = 2 ^ n + 3 ^ n := by
  sorry

end OMA.S_mse_1425736
