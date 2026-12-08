import Mathlib

/-!
# (1 + 1/n!)^(2n) → 1

The question: evaluate `lim_{n→∞} (1 + 1/n!)^(2n)`. The limit is `1`. The term is at least `1`, and `1 + y ≤ eʸ` gives `(1 + 1/n!)^(2n) ≤ exp(2n/n!) ≤ exp(4/n)` for `n ≥ 2` (as `n! ≥ n(n − 1)`), which tends to `1`.

Source: https://math.stackexchange.com/questions/317889
-/

namespace OMA.S_mse_317889

theorem main : Filter.Tendsto (fun n : ℕ => (1 + 1 / (Nat.factorial n : ℝ)) ^ (2 * n)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mse_317889
