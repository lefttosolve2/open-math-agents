import Mathlib

/-!
# f(x) = x⁷ + x⁵ + x³ + x is a bijection of ℝ

The question: show that `f : ℝ → ℝ`, `f(x) = x⁷ + x⁵ + x³ + x`, is bijective. Odd powers are strictly increasing, so `f` is strictly increasing and injective. `f` is continuous with `f(x) ≥ x` for `x ≥ 0` and `f(x) ≤ x` for `x ≤ 0`, so it tends to `±∞` at `±∞` and is onto.

Source: https://math.stackexchange.com/questions/2583053
-/

namespace OMA.S_mse_2583053

theorem main : Function.Bijective (fun x : ℝ => x ^ 7 + x ^ 5 + x ^ 3 + x) := by
  sorry

end OMA.S_mse_2583053
