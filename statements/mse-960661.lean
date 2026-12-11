import Mathlib

/-!
# a(n+1) = (a(n) - 1)/(a(n) + 1), a(1) = 1389: values of a(2000) and a(2001)

The question: with `a_{n+1} = (a_n - 1)/(a_n + 1)` and `a_1 = 1389`, find `a_2000` and `a_2001`. Answer: the sequence has period 4, so `a_2000 = a_4 = -695/694` and `a_2001 = a_1 = 1389`. Formalized over `ℚ`.

Source: https://math.stackexchange.com/questions/960661
-/

namespace OMA.S_mse_960661

theorem main : ∀ a : ℕ → ℚ, a 1 = 1389 → (∀ n : ℕ, 1 ≤ n → a (n + 1) = (a n - 1) / (a n + 1)) → a 2000 = -695 / 694 ∧ a 2001 = 1389 := by
  sorry

end OMA.S_mse_960661
