import Mathlib

/-!
# f(x) = 1/x³ − x³ is decreasing on x > 0

The question: for `f(x) = 1/x³ − x³`, `x > 0`, show `f` is decreasing. Proved strictly decreasing on `(0, ∞)` without derivatives: for `0 < x < y`, `x³ < y³`, so `1/y³ < 1/x³` and `−y³ < −x³`.

Source: https://math.stackexchange.com/questions/1395266
-/

namespace OMA.S_mse_1395266

theorem main : StrictAntiOn (fun x : ℝ => 1 / x ^ 3 - x ^ 3) (Set.Ioi 0) := by
  sorry

end OMA.S_mse_1395266
