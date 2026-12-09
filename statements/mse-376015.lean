import Mathlib

/-!
# Σ ln(cos(1/n)) converges

The question: does `Σ log(cos(1/n))` converge? It converges (absolutely): with `x = 1/n ∈ [0, 1]`, `1 − x²/2 ≤ cos x ≤ 1`, so `−x² ≤ log(cos x) ≤ 0` and `|log(cos(1/n))| ≤ 1/n²`. The sum is indexed from `n = 0`; that term is `log(cos 0) = 0`, since `1/0 = 0` in Lean.

Source: https://math.stackexchange.com/questions/376015
-/

namespace OMA.S_mse_376015

theorem main : Summable (fun n : ℕ => Real.log (Real.cos (1 / n))) := by
  sorry

end OMA.S_mse_376015
