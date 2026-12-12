import Mathlib

/-!
# The sequence u_{n+1} = u_n/2 + 1/u_n from u_0 = 2 is monotonic

The question takes `u_0 = 2` and `u_{n+1} = u_n / 2 + 1 / u_n` and asks to prove that the sequence is monotonic.
Formalized here as the precise answer: it is strictly decreasing.

Source: https://math.stackexchange.com/questions/2226280
-/

namespace OMA.S_mse_2226280

theorem main : ∀ u : ℕ → ℝ, u 0 = 2 → (∀ n : ℕ, u (n + 1) = u n / 2 + 1 / u n) → StrictAnti u := by
  sorry

end OMA.S_mse_2226280
