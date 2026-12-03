import Mathlib

/-!
# Order of a^s when gcd(s, k) = 1

If `ord_m a = k` and `gcd(s, k) = 1`, then `ord_m a^s = k`. Formalized in the unit group of `ZMod m`.

Source: https://math.stackexchange.com/questions/213356
-/

namespace OMA.S_mse_213356

theorem main : ∀ (m : ℕ) (a : (ZMod m)ˣ) (s k : ℕ), orderOf a = k → Nat.gcd s k = 1 → orderOf (a ^ s) = k := by
  sorry

end OMA.S_mse_213356
