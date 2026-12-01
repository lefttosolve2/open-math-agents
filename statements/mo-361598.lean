import Mathlib

/-!
# Integrality of Cigler's recurrence for q-polynomials

Source: https://mathoverflow.net/questions/361598

The indeterminate q is represented by `X` and the recurrence is evaluated in
`RatFunc ℚ`. The polynomial gcd is normalized to be monic. For positive m and n
the monic gcd of their q-integers is the q-integer at `Nat.gcd m n`.
The recurrence together with the value at one determines the positive-index
terms, since every divisor greater than one gives a strictly smaller index.
-/

namespace OMA.S_mo_361598

open Polynomial

noncomputable def qInt (n : ℕ) : ℤ[X] := ∑ j ∈ Finset.range n, X ^ j

noncomputable def normalizingPolynomial (n : ℕ) : ℤ[X] :=
  ∏ j ∈ Finset.range n, qInt (Nat.gcd (j + 1) n)

noncomputable def embed : ℤ[X] →+* RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))

noncomputable def recurrenceRHS (r : ℕ → RatFunc ℚ) (n : ℕ) : RatFunc ℚ :=
  (∑ d ∈ n.divisors.filter (fun d => 1 < d),
    (-1 : RatFunc ℚ) ^ d *
      (embed (normalizingPolynomial n) /
        ((d : RatFunc ℚ) * (embed (normalizingPolynomial (n / d))) ^ d)) *
      r (n / d) ^ d) +
    (1 - embed X) ^ (n - 1) * embed (normalizingPolynomial n) /
      ((n : RatFunc ℚ) * embed (qInt n))

theorem main : ∀ r : ℕ → RatFunc ℚ, r 1 = 1 →
    (∀ n, 1 < n → r n = recurrenceRHS r n) →
    ∀ n, 0 < n → ∃ p : ℤ[X], embed p = r n := by
  sorry

end OMA.S_mo_361598
