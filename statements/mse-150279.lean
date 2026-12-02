import Mathlib

/-!
# Fermat's little theorem via congruences modulo p

The question asks for a proof of Fermat's little theorem using congruence modulo `p`.
Formalized here: for a prime `p` and an integer `a`, `a ^ p ≡ a (mod p)`.

Source: https://math.stackexchange.com/questions/150279
-/

namespace OMA.S_mse_150279

theorem main : ∀ p : ℕ, p.Prime → ∀ a : ℤ, a ^ p ≡ a [ZMOD p] := by
  sorry

end OMA.S_mse_150279
