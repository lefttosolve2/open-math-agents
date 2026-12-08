import Mathlib

/-!
# Σ n·log n/eⁿ converges

The question: test the convergence of `Σ_{n≥1} n·log n/eⁿ`. It converges: `log n ≤ n`, so the terms are at most `n²·(e⁻¹)ⁿ`, a convergent series. The sum is indexed from `n = 0`; that term is `0`.

Source: https://math.stackexchange.com/questions/326609
-/

namespace OMA.S_mse_326609

theorem main : Summable (fun n : ℕ => (n : ℝ) * Real.log n / Real.exp n) := by
  sorry

end OMA.S_mse_326609
