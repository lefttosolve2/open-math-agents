import Mathlib

/-!
# 11 ∣ 3^{3n+2} + 2^{4n+1}

The question asks how to prove that `3^{3n+2} + 2^{4n+1}` is a multiple of `11`.
Formalized here for natural `n`.

Source: https://math.stackexchange.com/questions/2120988
-/

namespace OMA.S_mse_2120988

theorem main : ∀ n : ℕ, 11 ∣ 3 ^ (3 * n + 2) + 2 ^ (4 * n + 1) := by
  sorry

end OMA.S_mse_2120988
