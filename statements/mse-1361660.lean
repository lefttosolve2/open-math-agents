import Mathlib

/-!
# a_n = a_{n-1} + n^2 a_{n-2} with a_1 = 2, a_2 = 6 gives a_n = (n+1)!

The question defines `a_1 = 2`, `a_2 = 6`, `a_n = a_{n-1} + n²·a_{n-2}` for `n > 2`, and asks to show `a_n = (n+1)!`.
Formalized here for a natural-number sequence: `a_n = (n+1)!` for every `n ≥ 1`.

Source: https://math.stackexchange.com/questions/1361660
-/

namespace OMA.S_mse_1361660

theorem main : ∀ a : ℕ → ℕ, a 1 = 2 → a 2 = 6 → (∀ n : ℕ, 3 ≤ n → a n = a (n - 1) + n ^ 2 * a (n - 2)) → ∀ n : ℕ, 1 ≤ n → a n = Nat.factorial (n + 1) := by
  sorry

end OMA.S_mse_1361660
