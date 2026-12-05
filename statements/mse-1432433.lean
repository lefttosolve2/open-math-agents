import Mathlib

/-!
# For a prime p, (p − 1)! ≡ p − 1 (mod 1 + 2 + ⋯ + (p − 1))

The question asks, as an application of Wilson's theorem, to show that `(p − 1)! ≡ p − 1 (mod 1 + 2 + ⋯ + (p − 1))` for a prime `p`.
Formalized here with the modulus written as `∑_{i < p} i`.

Source: https://math.stackexchange.com/questions/1432433
-/

namespace OMA.S_mse_1432433

theorem main : ∀ p : ℕ, p.Prime → Nat.factorial (p - 1) ≡ p - 1 [MOD ∑ i ∈ Finset.range p, i] := by
  sorry

end OMA.S_mse_1432433
