import Mathlib

/-!
# ∛(x³ − 1) − x − 2 → −2 as x → ∞

The question: find `lim_{x→∞} (∛(x³ − 1) − x − 2)`. The limit is `−2`. The real cube root is written as `(x³ − 1)^(1/3)` (`rpow`), which is the real cube root for `x ≥ 1`. For `x ≥ 2`, `x − 1/x² ≤ ∛(x³ − 1) ≤ x`, since `((x³ − 1)/x²)³ ≤ x³ − 1` (as `(x³ − 1)² ≤ x⁶`).

Source: https://math.stackexchange.com/questions/871073
-/

namespace OMA.S_mse_871073

theorem main : Filter.Tendsto (fun x : ℝ => (x ^ 3 - 1) ^ ((1 : ℝ) / 3) - x - 2) Filter.atTop (nhds (-2)) := by
  sorry

end OMA.S_mse_871073
