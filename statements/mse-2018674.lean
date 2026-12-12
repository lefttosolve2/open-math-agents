import Mathlib

/-!
# a^p ≡ a (mod p) for prime p

The question asks to prove `a^p ≡ a (mod p)` for a prime `p`.
Formalized here for every integer `a`.

Source: https://math.stackexchange.com/questions/2018674
-/

namespace OMA.S_mse_2018674

theorem main : ∀ (p : ℕ) (a : ℤ), p.Prime → a ^ p ≡ a [ZMOD p] := by
  sorry

end OMA.S_mse_2018674
