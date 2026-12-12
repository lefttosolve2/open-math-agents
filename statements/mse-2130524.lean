import Mathlib

/-!
# A sequence with contracting differences converges

The question takes a real sequence with `|a_{n+2} - a_{n+1}| ≤ c |a_{n+1} - a_n|` for all `n`, where `0 < c < 1`, and asks to prove that `(a_n)` converges.
Formalized here as the existence of a real limit.

Source: https://math.stackexchange.com/questions/2130524
-/

namespace OMA.S_mse_2130524

theorem main : ∀ (a : ℕ → ℝ) (c : ℝ), 0 < c → c < 1 → (∀ n : ℕ, |a (n + 2) - a (n + 1)| ≤ c * |a (n + 1) - a n|) → ∃ L : ℝ, Filter.Tendsto a Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_2130524
