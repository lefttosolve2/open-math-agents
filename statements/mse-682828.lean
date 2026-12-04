import Mathlib

/-!
# Every number 6k+5 has a prime divisor of the form 6n+5

The question asks to show that `m = 6k + 5` has at least one prime divisor of the form `6n + 5`.
Formalized here for every natural `k`, with "of the form `6n + 5`" as `p % 6 = 5`.

Source: https://math.stackexchange.com/questions/682828
-/

namespace OMA.S_mse_682828

theorem main : ∀ k : ℕ, ∃ p : ℕ, p.Prime ∧ p ∣ 6 * k + 5 ∧ p % 6 = 5 := by
  sorry

end OMA.S_mse_682828
