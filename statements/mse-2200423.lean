import Mathlib

/-!
# For odd x, the numbers x, (x²−1)/2, (x²+1)/2 are pairwise coprime

The question: show that for `x` odd, `gcd(x, (x² − 1)/2, (x² + 1)/2) = 1`. Formalized in the stronger pairwise form the asker was attempting: each pair among `x`, `(x² − 1)/2`, `(x² + 1)/2` has gcd `1` (which gives the gcd of all three).

Source: https://math.stackexchange.com/questions/2200423
-/

namespace OMA.S_mse_2200423

theorem main : ∀ x : ℤ, Odd x → Int.gcd x ((x ^ 2 - 1) / 2) = 1 ∧ Int.gcd x ((x ^ 2 + 1) / 2) = 1 ∧ Int.gcd ((x ^ 2 - 1) / 2) ((x ^ 2 + 1) / 2) = 1 := by
  sorry

end OMA.S_mse_2200423
