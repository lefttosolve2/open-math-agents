import Mathlib

/-!
# A composite n > 4 divides (n - 1)!

The question asks to prove that if `n > 4` is composite, then `n ∣ (n - 1)!`. Composite is formalized as `¬ n.Prime` together with `n > 4`.

Source: https://math.stackexchange.com/questions/468062
-/

namespace OMA.S_mse_468062

theorem main : ∀ n : ℕ, 4 < n → ¬ Nat.Prime n → n ∣ Nat.factorial (n - 1) := by
  sorry

end OMA.S_mse_468062
