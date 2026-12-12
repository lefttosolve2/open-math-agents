import Mathlib

/-!
# p ≡ 3 (mod 8) ⟹ 2^((p−1)/2)·(p−1)! ≡ 1 (mod p)

The question: `p` an odd prime with `p ≡ 3 (mod 8)`. Show that `2^((p−1)/2)·(p−1)! ≡ 1 (mod p)`. The proof combines Wilson's theorem with Euler's criterion: `2` is a non-residue modulo such `p`.

Source: https://math.stackexchange.com/questions/242007
-/

namespace OMA.S_mse_242007

theorem main : ∀ p : ℕ, p.Prime → p % 8 = 3 → 2 ^ ((p - 1) / 2) * Nat.factorial (p - 1) ≡ 1 [MOD p] := by
  sorry

end OMA.S_mse_242007
