import Mathlib

/-!
# If an arithmetic series has equal sums of its first g and first h terms (g ≠ h), the sum of its first g + h terms is 0

The question: the sums of the first `g` and the first `h` terms of an arithmetic series are equal, with `g ≠ h`; show the sum of the first `g + h` terms is `0`. Terms are `a + kd` for `k = 0, 1, …`. With `Sₙ = na + n(n − 1)d/2`, `S_g = S_h` gives `(g − h)(a + (g + h − 1)d/2) = 0`, so `a + (g + h − 1)d/2 = 0` and `S_{g+h} = (g + h)(a + (g + h − 1)d/2) = 0`.

Source: https://math.stackexchange.com/questions/2440725
-/

namespace OMA.S_mse_2440725

theorem main : ∀ (a d : ℝ) (g h : ℕ), g ≠ h → ∑ k ∈ Finset.range g, (a + k * d) = ∑ k ∈ Finset.range h, (a + k * d) → ∑ k ∈ Finset.range (g + h), (a + k * d) = 0 := by
  sorry

end OMA.S_mse_2440725
