import Mathlib

/-!
# If a_n > 0 and a_n -> L > 0 then a_n^(1/n) -> 1

The question asks to prove or disprove: if `a_n > 0` and `a_n` has a positive limit, then `a_n^{1/n} → 1`.
Formalized here (it is true) for a real sequence indexed by `ℕ`, with the `n`-th root as a real power `a_n ^ (1/n)`.

Source: https://math.stackexchange.com/questions/1239740
-/

namespace OMA.S_mse_1239740

theorem main : ∀ (a : ℕ → ℝ) (L : ℝ), (∀ n, 0 < a n) → 0 < L → Filter.Tendsto a Filter.atTop (nhds L) → Filter.Tendsto (fun n : ℕ => a n ^ (1 / (n : ℝ))) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mse_1239740
