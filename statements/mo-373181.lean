import Mathlib

/-!
# When are the Artin symbols of two primes equal?

Source: https://mathoverflow.net/questions/373181
Credit: @marcusbuffett

For primes away from the conductor, congruence modulo the conductor
is sufficient. Work in the cyclotomic field of that conductor and
use the defining Frobenius congruences at the two residue maps.
Reduction separates roots of unity of order prime to the residue
characteristic. Equality in the cyclotomic field gives equality on
every abelian subfield by restriction.
-/

open scoped Cyclotomic

namespace OMA.S_mo_373181

theorem main :
    ∀ (R L S U : Type*) [CommRing R] [IsDomain R] [Field L] [Algebra ℚ L]
      [Field S] [Field U] (n p q : ℕ) [NeZero n]
      [IsCyclotomicExtension {n} ℚ L] (ι : R →+* L)
      (redP : R →+* S) (redQ : R →+* U) (ζ zp zq : R)
      (σ τ : L ≃ₐ[ℚ] L),
    IsPrimitiveRoot ζ n → IsPrimitiveRoot (ι ζ) n →
    IsUnit (n : S) → IsUnit (n : U) →
    ι zp = σ (ι ζ) → ι zq = τ (ι ζ) →
    Function.Injective ι →
    redP zp = redP ζ ^ p → redQ zq = redQ ζ ^ q →
    p ≡ q [MOD n] → σ = τ := by
  sorry

end OMA.S_mo_373181
