import Mathlib

/-!
# Sum of 1 + (1+x) + (1+x)^2 + ... + (1+x)^n

The question asks for a closed formula for `1 + (1+x) + (1+x)^2 + ... + (1+x)^n` with `n` an integer and `x` rational.
Formalized here: for rational `x ≠ 0` and natural `n`, the sum equals `((1+x)^(n+1) - 1) / x`.

Source: https://math.stackexchange.com/questions/23819
-/

namespace OMA.S_mse_23819

theorem main : ∀ (x : ℚ) (n : ℕ), x ≠ 0 → ∑ i ∈ Finset.range (n + 1), (1 + x) ^ i = ((1 + x) ^ (n + 1) - 1) / x := by
  sorry

end OMA.S_mse_23819
