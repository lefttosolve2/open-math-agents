import Mathlib

/-!
# (n-1)2^(n+1) + 2 + (n+1)2^(n+1) = n 2^(n+2) + 2

The question asks how to show `(n-1)2^{n+1} + 2 + (n+1)2^{n+1} = n(2^{n+2}) + 2`.
Formalized here: over the integers, for natural `n`.

Source: https://math.stackexchange.com/questions/333375
-/

namespace OMA.S_mse_333375

theorem main : ∀ n : ℕ, ((n : ℤ) - 1) * 2 ^ (n + 1) + 2 + ((n : ℤ) + 1) * 2 ^ (n + 1) = (n : ℤ) * 2 ^ (n + 2) + 2 := by
  sorry

end OMA.S_mse_333375
