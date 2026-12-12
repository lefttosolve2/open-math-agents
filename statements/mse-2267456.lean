import Mathlib

/-!
# C(n, p) ≡ ⌊n/p⌋ (mod p) for a prime p

The question asks to prove `C(n, p) ≡ ⌊n/p⌋ (mod p)`, where `n` is a natural number and `p` is a prime.
Formalized here with `⌊n/p⌋` as natural-number division `n / p`.

Source: https://math.stackexchange.com/questions/2267456
-/

namespace OMA.S_mse_2267456

theorem main : ∀ p n : ℕ, p.Prime → n.choose p ≡ n / p [MOD p] := by
  sorry

end OMA.S_mse_2267456
