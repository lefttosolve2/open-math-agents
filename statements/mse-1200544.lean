import Mathlib

/-!
# ∛(x + 1) − ∛x → 0 as x → ∞

The question: find `lim_{x→∞} (∛(x + 1) − ∛x)`. The limit is `0`: with `a = (x + 1)^(1/3)`, `b = x^(1/3) ≥ 1` (for `x ≥ 1`), `(a − b)(a² + ab + b²) = a³ − b³ = 1`, so `0 ≤ a − b ≤ 1/b`, and `b → ∞`. The cube root is written as the real power `(·)^(1/3)` (`rpow`), which is the real cube root for `x ≥ 0`.

Source: https://math.stackexchange.com/questions/1200544
-/

namespace OMA.S_mse_1200544

theorem main : Filter.Tendsto (fun x : ℝ => (x + 1) ^ ((1 : ℝ) / 3) - x ^ ((1 : ℝ) / 3)) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_1200544
