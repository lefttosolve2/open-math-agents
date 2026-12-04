import Mathlib

/-!
# Any prime factor of x! + 1 is larger than x

The question asks to prove that any prime factor of `x! + 1` is larger than `x`.
Formalized here for natural `x`.

Source: https://math.stackexchange.com/questions/1672990
-/

namespace OMA.S_mse_1672990

theorem main : ∀ x p : ℕ, p.Prime → p ∣ x.factorial + 1 → x < p := by
  sorry

end OMA.S_mse_1672990
