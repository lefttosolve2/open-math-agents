import Mathlib

/-!
# √(A + √B) = √((A + C)/2) + √((A − C)/2) with C = √(A² − B)

The question: prove `√(A + √B) = √((A + C)/2) + √((A − C)/2)` where `C = √(A² − B)`, and see how to find the right side from the left. Stated for `A ≥ 0` and `0 ≤ B ≤ A²`, where every root is real. With `p, q` the two roots on the right, `p² + q² = A` and `pq = √((A² − C²)/4) = √B/2`, so `(p + q)² = A + √B` and `p + q ≥ 0`.

Source: https://math.stackexchange.com/questions/1542968
-/

namespace OMA.S_mse_1542968

theorem main : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → B ≤ A ^ 2 → Real.sqrt (A + Real.sqrt B) = Real.sqrt ((A + Real.sqrt (A ^ 2 - B)) / 2) + Real.sqrt ((A - Real.sqrt (A ^ 2 - B)) / 2) := by
  sorry

end OMA.S_mse_1542968
