import Mathlib

/-!
# Σ (1/k)·sin((−1)ᵏ/(1 + k²)) converges

The question: does `Σ_{k≥1} (1/k) sin((−1)ᵏ/(1 + k²))` converge or diverge? It converges, absolutely. The series is indexed from `k = 0` here, whose term is `0` (`1/0 = 0`). Since `|sin t| ≤ |t|`, the `k`-th term is at most `1/(k(1 + k²)) ≤ 1/k³`.

Source: https://math.stackexchange.com/questions/2013416
-/

namespace OMA.S_mse_2013416

theorem main : Summable (fun k : ℕ => 1 / (k : ℝ) * Real.sin ((-1) ^ k / (1 + (k : ℝ) ^ 2))) := by
  sorry

end OMA.S_mse_2013416
