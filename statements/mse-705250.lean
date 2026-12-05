import Mathlib

/-!
# A bounded sequence with a_{n+1} >= a_n - 1/2^n converges

The question asks how to show that a bounded real sequence `(a_n)` with `a_{n+1} ≥ a_n - 1/2^n` converges.
Formalized here: if `a : ℕ → ℝ` is bounded and `a (n+1) ≥ a n - 1 / 2 ^ n` for all `n`, then there is a real `L` with `a n → L`.

Source: https://math.stackexchange.com/questions/705250
-/

namespace OMA.S_mse_705250

theorem main : ∀ a : ℕ → ℝ, (∃ M : ℝ, ∀ n, |a n| ≤ M) → (∀ n, a (n + 1) ≥ a n - 1 / 2 ^ n) → ∃ L : ℝ, Filter.Tendsto a Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_705250
