import Mathlib

/-!
# (1·3·5⋯(2n-1))/(1·2·3⋯n) ≤ 2ⁿ

The question asks to prove by induction that `(1·3·5⋯(2n-1))/(1·2·3⋯n) ≤ 2ⁿ` for all natural `n`. The odd product is written as `∏_{k<n} (2k+1)`.

Source: https://math.stackexchange.com/questions/822526
-/

namespace OMA.S_mse_822526

theorem main : ∀ n : ℕ, (∏ k ∈ Finset.range n, (2 * (k : ℝ) + 1)) / (Nat.factorial n : ℝ) ≤ 2 ^ n := by
  sorry

end OMA.S_mse_822526
