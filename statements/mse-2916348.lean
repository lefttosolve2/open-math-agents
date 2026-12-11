import Mathlib

/-!
# Induction step for a_n = 13 a_{n-1} - 40 a_{n-2} with a_n = 7*5^n - 3*8^n

The question gives `a_{k-1} = 7·5^{k-1} − 3·8^{k-1}` and `a_k = 7·5^k − 3·8^k` for the recurrence `a_n = 13a_{n-1} − 40a_{n-2}` and asks to prove the formula for `a_{k+1}`.
Formalized here: for `a : ℕ → ℤ` obeying the recurrence, if the formula holds at `m` and `m+1` it holds at `m+2`.

Source: https://math.stackexchange.com/questions/2916348
-/

namespace OMA.S_mse_2916348

theorem main : ∀ a : ℕ → ℤ, (∀ n, a (n + 2) = 13 * a (n + 1) - 40 * a n) → ∀ m : ℕ, a m = 7 * 5 ^ m - 3 * 8 ^ m → a (m + 1) = 7 * 5 ^ (m + 1) - 3 * 8 ^ (m + 1) → a (m + 2) = 7 * 5 ^ (m + 2) - 3 * 8 ^ (m + 2) := by
  sorry

end OMA.S_mse_2916348
