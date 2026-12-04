import Mathlib

/-!
# 1·2 + 2·3 + ... + n(n+1) = n(n+1)(n+2)/3

The question asks for a formula for `S_n = 1·2 + 2·3 + ... + n(n+1)`.
Formalized as the closed form `n(n+1)(n+2)/3`, computed in ℚ.

Source: https://math.stackexchange.com/questions/347585
-/

namespace OMA.S_mse_347585

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ((k : ℚ) * ((k : ℚ) + 1)) = (n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2) / 3 := by
  sorry

end OMA.S_mse_347585
