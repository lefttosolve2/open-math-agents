import Mathlib

/-!
# Closed formula for a_{n+1} = (n+1) a_n + n!

The question asks for a closed formula for `a_{n+1} = (n+1) a_n + n!` with `a_0 = 0`.
Formalized here: if `a 0 = 0` and `a (n+1) = (n+1) * a n + n!` for all `n`, then `a n = n! * ∑ i < n, 1/(i+1)` (rational values), i.e. `n!` times the `n`-th harmonic number.

Source: https://math.stackexchange.com/questions/1700363
-/

namespace OMA.S_mse_1700363

theorem main : ∀ a : ℕ → ℚ, a 0 = 0 → (∀ n : ℕ, a (n + 1) = ((n : ℚ) + 1) * a n + (Nat.factorial n : ℚ)) → ∀ n : ℕ, a n = (Nat.factorial n : ℚ) * ∑ i ∈ Finset.range n, 1 / ((i : ℚ) + 1) := by
  sorry

end OMA.S_mse_1700363
