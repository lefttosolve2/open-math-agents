import Mathlib

/-!
# (k!)^2 divides (2k+2)!

The question asks for a proof that `(k!)^2` divides `(2k+2)!`.
Formalized here: that divisibility for every natural number `k`.

Source: https://math.stackexchange.com/questions/1894632
-/

namespace OMA.S_mse_1894632

theorem main : ∀ k : ℕ, (k.factorial) ^ 2 ∣ (2 * k + 2).factorial := by
  sorry

end OMA.S_mse_1894632
