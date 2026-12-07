import Mathlib

/-!
# (n!)ⁿ / n^(n²) → 0

The question: prove `lim_{n→∞} (n!)ⁿ / n^(n²) = 0`. The term is `(n!/nⁿ)ⁿ`, and since `0 ≤ n!/nⁿ ≤ 1` it is at most `n!/nⁿ` for `n ≥ 1`, which tends to `0`.

Source: https://math.stackexchange.com/questions/3773124
-/

namespace OMA.S_mse_3773124

theorem main : Filter.Tendsto (fun n : ℕ => (Nat.factorial n : ℝ) ^ n / (n : ℝ) ^ (n ^ 2)) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_3773124
