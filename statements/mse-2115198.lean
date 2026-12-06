import Mathlib

/-!
# If the sides of a triangle satisfy a² + b² = k c², then k > 1/2

The question: if the sides `a, b, c` of a triangle satisfy `a² + b² = k c²`, prove `k > 1/2`. A triangle is encoded as positive reals satisfying the three strict triangle inequalities. From `c < a + b`: `c² < (a + b)² ≤ 2(a² + b²) = 2k c²`, so `k > 1/2`.

Source: https://math.stackexchange.com/questions/2115198
-/

namespace OMA.S_mse_2115198

theorem main : ∀ a b c k : ℝ, 0 < a → 0 < b → 0 < c → a < b + c → b < a + c → c < a + b → a ^ 2 + b ^ 2 = k * c ^ 2 → 1 / 2 < k := by
  sorry

end OMA.S_mse_2115198
