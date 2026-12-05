import Mathlib

/-!
# a_n = n(a_{n-1} + a_{n-2}) with a_0 = 1, a_1 = 2 gives a_n = (n+1)!

The question asks for a formula for `a_n` when `a_0 = 1`, `a_1 = 2` and `a_n = n(a_{n-1} + a_{n-2})` for `n ≥ 2`; the computed terms suggest `(n+1)!`.
Formalized here for a natural-number sequence: `a_n = (n+1)!` for every `n`.

Source: https://math.stackexchange.com/questions/1932388
-/

namespace OMA.S_mse_1932388

theorem main : ∀ a : ℕ → ℕ, a 0 = 1 → a 1 = 2 → (∀ n : ℕ, a (n + 2) = (n + 2) * (a (n + 1) + a n)) → ∀ n : ℕ, a n = Nat.factorial (n + 1) := by
  sorry

end OMA.S_mse_1932388
