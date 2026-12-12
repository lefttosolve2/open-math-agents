import Mathlib

/-!
# 7 divides 4^(2ⁿ) + 2^(2ⁿ) + 1

The question: prove by induction that `7 ∣ 4^(2ⁿ) + 2^(2ⁿ) + 1` for `n ∈ ℕ`. Stated for every natural `n`, including `n = 0`. With `x = 2^(2ⁿ)`, `4^(2ⁿ) = x²`; squaring swaps the residues `2` and `4` mod `7`, so `x ≡ 2` or `4`, and `x² + x + 1 ≡ 0 (mod 7)` in both cases.

Source: https://math.stackexchange.com/questions/4016714
-/

namespace OMA.S_mse_4016714

theorem main : ∀ n : ℕ, 7 ∣ 4 ^ (2 ^ n) + 2 ^ (2 ^ n) + 1 := by
  sorry

end OMA.S_mse_4016714
