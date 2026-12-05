import Mathlib

/-!
# a^2 is never a primitive root mod an odd prime p

The question asks to prove that for an odd prime `p`, `a^2` is never a primitive root mod `p`. Formalized in `ZMod p`: the multiplicative order of `a^2` is never `p - 1`.

Source: https://math.stackexchange.com/questions/121909
-/

namespace OMA.S_mse_121909

theorem main : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ a : ZMod p, orderOf (a ^ 2) ≠ p - 1 := by
  sorry

end OMA.S_mse_121909
