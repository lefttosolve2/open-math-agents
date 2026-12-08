import Mathlib

/-!
# (1/√n)(1 + 1/√2 + ⋯ + 1/√n) → 2

The question: evaluate `lim_{n→∞} (1/√n)(1 + 1/√2 + 1/√3 + ⋯ + 1/√n)` without a Riemann sum. The limit is `2`. By induction `2√(n + 1) − 2 ≤ Σ_{k=1}^{n} 1/√k ≤ 2√n`, so the expression lies between `2 − 2/√n` and `2` for `n ≥ 1`.

Source: https://math.stackexchange.com/questions/1815371
-/

namespace OMA.S_mse_1815371

theorem main : Filter.Tendsto (fun n : ℕ => (1 / Real.sqrt n) * ∑ k ∈ Finset.Icc 1 n, 1 / Real.sqrt k) Filter.atTop (nhds 2) := by
  sorry

end OMA.S_mse_1815371
