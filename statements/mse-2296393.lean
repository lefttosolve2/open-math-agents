import Mathlib

/-!
# (1/√n) Σ_{k=1}^{n} 1/(√(2k) + √(2k + 2)) → √2/2

The question: find `lim_{n→∞} (1/√n)(1/(√2 + √4) + 1/(√4 + √6) + ⋯ + 1/(√(2n) + √(2n + 2)))`. The limit is `√2/2 = 1/√2`: each term is `(√(2k + 2) − √(2k))/2`, so the sum telescopes to `(√(2n + 2) − √2)/2`.

Source: https://math.stackexchange.com/questions/2296393
-/

namespace OMA.S_mse_2296393

theorem main : Filter.Tendsto (fun n : ℕ => 1 / Real.sqrt n * ∑ k ∈ Finset.Icc 1 n, 1 / (Real.sqrt (2 * k) + Real.sqrt (2 * k + 2))) Filter.atTop (nhds (Real.sqrt 2 / 2)) := by
  sorry

end OMA.S_mse_2296393
