import Mathlib

/-!
# Σ k!/kᵏ converges

The question: does `Σ_{k ≥ 1} k!/kᵏ` converge? (The ratio test gives the limit `1/e`, not `1`.) It converges: by Bernoulli, `(1 + 1/k)ᵏ ≥ 2`, so `(k + 1)!/(k + 1)^{k+1} = k!/(k + 1)ᵏ ≤ (1/2)·k!/kᵏ`, and by induction `k!/kᵏ ≤ 2·(1/2)ᵏ`. The `k = 0` term is `0!/0⁰ = 1`.

Source: https://math.stackexchange.com/questions/1619509
-/

namespace OMA.S_mse_1619509

theorem main : Summable (fun k : ℕ => (k.factorial : ℝ) / (k : ℝ) ^ k) := by
  sorry

end OMA.S_mse_1619509
