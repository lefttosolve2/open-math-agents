import Mathlib

/-!
# The product of two primitive roots mod p is a quadratic residue

The question asks to prove that if `p` is an odd prime and `a, b` are primitive roots mod `p`, then `ab` is a quadratic residue mod `p`. Formalized in `ZMod p`, with a primitive root meaning an element of multiplicative order `p - 1`.

Source: https://math.stackexchange.com/questions/567482
-/

namespace OMA.S_mse_567482

theorem main : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ a b : ZMod p, orderOf a = p - 1 → orderOf b = p - 1 → IsSquare (a * b) := by
  sorry

end OMA.S_mse_567482
