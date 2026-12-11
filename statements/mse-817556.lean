import Mathlib

/-!
# C(2p, p) ≡ 2 (mod p) for prime p

The question asks: let `p` be a prime number; show that the binomial coefficient `C(2p, p)` is congruent to `2` mod `p`.

Source: https://math.stackexchange.com/questions/817556
-/

namespace OMA.S_mse_817556

theorem main : ∀ p : ℕ, p.Prime → Nat.choose (2 * p) p ≡ 2 [MOD p] := by
  sorry

end OMA.S_mse_817556
