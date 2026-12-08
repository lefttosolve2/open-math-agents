import Mathlib

/-!
# Σ_{r=1}^{n} (1/2ʳ) tan(1/2ʳ) → 1 − cot 1

The question: evaluate `lim_{n→∞} Σ_{r=1}^{n} (1/2ʳ) tan(1/2ʳ)`. The limit is `1 − cot 1`, written `1 − 1/tan 1`. With `g(θ) = θ/tan θ`, `tan 2θ = 2 tan θ/(1 − tan²θ)` gives `θ tan θ = g(θ) − g(2θ)` for `0 < θ ≤ 1/2`, so the sum telescopes to `g(1/2ⁿ) − g(1)`, and `g(t) = cos t/sinc t → 1` as `t → 0`.

Source: https://math.stackexchange.com/questions/2764989
-/

namespace OMA.S_mse_2764989

theorem main : Filter.Tendsto (fun n : ℕ => ∑ r ∈ Finset.Icc 1 n, 1 / (2 : ℝ) ^ r * Real.tan (1 / (2 : ℝ) ^ r)) Filter.atTop (nhds (1 - 1 / Real.tan 1)) := by
  sorry

end OMA.S_mse_2764989
