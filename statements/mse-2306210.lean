import Mathlib

/-!
# a(n+1) = 3a(n) - 8 with a(1) = 4 is constant

The question asks for an explicit formula for `a(n+1) = 3a(n) - 8` with `a(1) = 4`, and how to prove `a_n = 4` by induction.
Formalized here for a real sequence: `a_n = 4` for every `n ≥ 1`.

Source: https://math.stackexchange.com/questions/2306210
-/

namespace OMA.S_mse_2306210

theorem main : ∀ a : ℕ → ℝ, a 1 = 4 → (∀ n : ℕ, 1 ≤ n → a (n + 1) = 3 * a n - 8) → ∀ n : ℕ, 1 ≤ n → a n = 4 := by
  sorry

end OMA.S_mse_2306210
