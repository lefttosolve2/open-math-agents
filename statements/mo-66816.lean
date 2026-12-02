import Mathlib

/-!
Source: https://mathoverflow.net/questions/66816

The question asks whether a known conjecture yields infinitely many prime
pairs obtained by swapping x and y in x²+n y², and whether a prime can have
arbitrarily many distinct friends with different values of n. We answer both
conditionally on Schinzel's Hypothesis H. We state its usual sign-invariant
form for integral polynomials irreducible over the rationals with no fixed
prime divisor of their product. Prime in ℤ allows either sign in the
hypothesis; the primes in both conclusions are positive. The local condition
uses evaluation in each prime residue field. Both x and y must be positive,
the paired primes must differ, and the parameter n must exceed one.
There is no posted answer on MathOverflow.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_66816

open Polynomial

def hypothesisH : Prop :=
  ∀ (ι : Type) [Fintype ι] (f : ι → ℤ[X]),
    (∀ i, Irreducible ((f i).map (Int.castRingHom ℚ))) →
    (∀ ℓ : ℕ, ℓ.Prime → ∃ r : ZMod ℓ, ∀ i, (f i).eval₂ (Int.castRingHom _) r ≠ 0) →
    ∀ B : ℤ, ∃ t : ℤ, B < t ∧ ∀ i, Prime ((f i).eval t)

def friends (p q n : ℤ) : Prop :=
  1 < n ∧ 1 < p ∧ Prime p ∧ 1 < q ∧ Prime q ∧ p ≠ q ∧
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ p = x^2+n*y^2 ∧ q = y^2+n*x^2

theorem main : hypothesisH →
    (∀ n : ℤ, 1 < n → ∀ B : ℤ, ∃ p q : ℤ, B < p ∧ B < q ∧ friends p q n) ∧
    (∀ (k : ℕ) (B : ℤ), ∃ p : ℤ, B < p ∧ 1 < p ∧ Prime p ∧
      ∃ q n : Fin k → ℤ, Function.Injective q ∧ Function.Injective n ∧
        ∀ i, friends p (q i) (n i)) := by
  sorry

end OMA.S_mo_66816
