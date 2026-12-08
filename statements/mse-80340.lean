import Mathlib

/-!
# ⁿ√(xⁿ + yⁿ) → max(x, y) for x, y > 0

The question: prove the convergence of `bₙ = ⁿ√(xⁿ + yⁿ)` for `x, y > 0`. The limit is `max(x, y)`; the root is the real power `(xⁿ + yⁿ)^(1/n)`. With `M = max(x, y)`, `Mⁿ ≤ xⁿ + yⁿ ≤ 2Mⁿ`, so `M ≤ bₙ ≤ 2^(1/n)·M` for `n ≥ 1`, and `2^(1/n) → 1`.

Source: https://math.stackexchange.com/questions/80340
-/

namespace OMA.S_mse_80340

theorem main : ∀ x y : ℝ, 0 < x → 0 < y → Filter.Tendsto (fun n : ℕ => (x ^ n + y ^ n) ^ (1 / (n : ℝ))) Filter.atTop (nhds (max x y)) := by
  sorry

end OMA.S_mse_80340
