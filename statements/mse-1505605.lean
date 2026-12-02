import Mathlib

/-!
# (a + b)^p ≡ a^p + b^p mod p

The question asks about the binomial formula modulo a prime, i.e. `(a + b)^p ≡ a^p + b^p (mod p)`.
Formalized here: for a prime `p` and `a b : ZMod p`, `(a + b) ^ p = a ^ p + b ^ p`.

Source: https://math.stackexchange.com/questions/1505605
-/

namespace OMA.S_mse_1505605

theorem main : ∀ (p : ℕ) [Fact p.Prime] (a b : ZMod p), (a + b) ^ p = a ^ p + b ^ p := by
  sorry

end OMA.S_mse_1505605
