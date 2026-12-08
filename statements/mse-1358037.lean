import Mathlib

/-!
# Σ sin²(1/k) converges

The question: does `Σ_{k ≥ 1} sin²(1/k)` converge? Yes, by comparison: `|sin x| ≤ |x|`, so `sin²(1/k) ≤ 1/k²`. The `k = 0` term is `sin(1/0)² = sin(0)² = 0` in Lean.

Source: https://math.stackexchange.com/questions/1358037
-/

namespace OMA.S_mse_1358037

theorem main : Summable (fun k : ℕ => Real.sin (1 / (k : ℝ)) ^ 2) := by
  sorry

end OMA.S_mse_1358037
