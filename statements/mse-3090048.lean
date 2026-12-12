import Mathlib

/-!
# Σ_{n ≥ 1} n/(1·3·5⋯(2n + 1)) = 1/2

The question: evaluate `Σ_{n=1}^∞ n/(1·3·5⋯(2n + 1))`; the expected result is `1/2`. With `Pₘ = 1·3⋯(2m − 1)`, the term is `(1/P_{n+1} − 1/P_{n+2})/2`, so the sum telescopes to `1/(2P₁) = 1/2`. The index is shifted to start at `0`: the `n`-th term here is `(n + 1)/∏_{k=0}^{n+1} (2k + 1)`.

Source: https://math.stackexchange.com/questions/3090048
-/

namespace OMA.S_mse_3090048

theorem main : HasSum (fun n : ℕ => ((n : ℝ) + 1) / ∏ k ∈ Finset.range (n + 2), (2 * (k : ℝ) + 1)) (1 / 2) := by
  sorry

end OMA.S_mse_3090048
