import Mathlib

/-!
# Σ ln(1 + 1/n²) converges

The question: does `Σ_{n≥1} ln(1 + 1/n²)` converge or diverge? It converges, since `0 ≤ ln(1 + t) ≤ t` gives terms at most `1/n²`. The series is indexed from `n = 0` here; that term is `ln(1 + 1/0) = ln 1 = 0` in Lean.

Source: https://math.stackexchange.com/questions/337403
-/

namespace OMA.S_mse_337403

theorem main : Summable (fun n : ℕ => Real.log (1 + 1 / (n : ℝ) ^ 2)) := by
  sorry

end OMA.S_mse_337403
