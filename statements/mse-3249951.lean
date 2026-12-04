import Mathlib

/-!
# If 3 ∤ n then n² leaves remainder 1 mod 3

The question asks to prove that if `3 ∤ n`, then `n²` has remainder `1` when divided by `3`.
Formalized here for every integer `n`, with the remainder as `n^2 % 3`.

Source: https://math.stackexchange.com/questions/3249951
-/

namespace OMA.S_mse_3249951

theorem main : ∀ n : ℤ, ¬ (3 : ℤ) ∣ n → n ^ 2 % 3 = 1 := by
  sorry

end OMA.S_mse_3249951
