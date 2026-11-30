import Mathlib

/-!
# Characterizing primes that split completely vs. primes with a given splitting behavior

Source: https://mathoverflow.net/questions/117296
-- Credit: @max-otc

Claim (as stated in the source): for a prime `p`, let
`Φₚ(x) = x^(p-1) + x^(p-2) + ⋯ + x + 1`. A prime `ℓ` divides a number of the form
`Φₚ(n)` (with `n` an integer) if and only if `ℓ = p` or `ℓ ≡ 1 (mod p)`.

(The source excerpt is cut off before the splitting-in-`ℚ(ζₚ)` reformulation, so only
the fully stated elementary claim is formalized.)
-/

-- Credit: @max-otc

namespace OMA.S_mo_117296

/-- The cyclotomic polynomial value `Φₚ(n) = n^(p-1) + ⋯ + n + 1`. -/
def Phi (p : ℕ) (n : ℤ) : ℤ := ∑ i ∈ Finset.range p, n ^ i

theorem main :
    ∀ p ℓ : ℕ, p.Prime → ℓ.Prime →
      ((∃ n : ℤ, (ℓ : ℤ) ∣ Phi p n) ↔ (ℓ = p ∨ ℓ ≡ 1 [MOD p])) := by
  sorry

end OMA.S_mo_117296
