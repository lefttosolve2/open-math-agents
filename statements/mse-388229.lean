import Mathlib

/-!
# a_n = a_{n-1} a_{n-2} + n with a_0 = a_1 = 1: a_2011 is odd

The question asks whether `a_2011` is odd for `a_n = a_{n-1}·a_{n-2} + n` (`n ≥ 2`), `a_0 = a_1 = 1`.
Formalized here for a natural-number sequence: `a_2011` is odd.

Source: https://math.stackexchange.com/questions/388229
-/

namespace OMA.S_mse_388229

theorem main : ∀ a : ℕ → ℕ, a 0 = 1 → a 1 = 1 → (∀ n : ℕ, a (n + 2) = a (n + 1) * a n + (n + 2)) → Odd (a 2011) := by
  sorry

end OMA.S_mse_388229
