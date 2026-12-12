import Mathlib

/-!
# lim k·a_n = k·lim a_n

The question asks to prove `lim k a_n = k lim a_n`.
Formalized here for real sequences: if `a_n → L` then `k a_n → k L`.

Source: https://math.stackexchange.com/questions/1056782
-/

namespace OMA.S_mse_1056782

theorem main : ∀ (k L : ℝ) (a : ℕ → ℝ), Filter.Tendsto a Filter.atTop (nhds L) → Filter.Tendsto (fun n => k * a n) Filter.atTop (nhds (k * L)) := by
  sorry

end OMA.S_mse_1056782
