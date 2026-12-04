import Mathlib

/-!
# A308643: Odd squarefree composite numbers k, divisible by the sum of their prime factors, sopfr (A001414).

Source: https://oeis.org/A308643
Credit: @bufoproover

A term is a natural number k that is odd, squarefree, and composite, and is
divisible by the sum of its prime factors. Composite means greater than 1 and
not prime. Since k is squarefree, summing its distinct prime factors gives the
same sum as counting them with multiplicity, as in A001414.

Robert Israel's comment of July 5, 2019 states that if p and q are distinct
odd primes and r = (p - 1) * (q - 1) - 1 is prime, then p * q * r is a term.
Assuming Dickson's conjecture, there are infinitely many such terms for
each fixed odd prime p. Infinitude counts distinct products, not sequence
indices, and there is no ordering restriction on p and q.

The eligible q for p = 3 are the entries of A063908 except 3; for p = 5
they are the entries of A156300 except 2; and for p = 7 they are the entries
of A153135 except 2. These three sequences respectively require q and
2 * q - 3, 4 * q - 5, or 6 * q - 7 to be prime.

The Dickson hypothesis is restricted to the two integer affine forms q and
(p - 1) * q - p for each odd prime p. Admissibility means that for each
prime modulus there is a positive natural input at which the modulus does
not divide the product of the two values. For an admissible pair the
hypothesis gives infinitely many natural inputs with both values positive
primes. The affine value is computed in the integers before testing
primality; converting it to a natural number sends nonpositive values to
zero, which is not prime. For the inclusion and the products, the formula
for r uses natural subtraction, which does not truncate for odd prime
inputs.
-/

namespace OMA.S_oeis_a308643

def IsTerm (k : ℕ) : Prop :=
  Odd k ∧ Squarefree k ∧ 1 < k ∧ ¬ Nat.Prime k ∧
    (Finset.sum k.primeFactors (fun d => d)) ∣ k

def thirdFactor (p q : ℕ) : ℕ :=
  (p - 1) * (q - 1) - 1

def Eligible (p q : ℕ) : Prop :=
  Nat.Prime q ∧ Odd q ∧ p ≠ q ∧ Nat.Prime (thirdFactor p q)

def affineValue (p q : ℕ) : ℤ :=
  ((p : ℤ) - 1) * (q : ℤ) - (p : ℤ)

def DicksonForForms : Prop :=
  ∀ p : ℕ, Nat.Prime p → Odd p →
    (∀ ℓ : ℕ, Nat.Prime ℓ →
      ∃ q : ℕ, 0 < q ∧ ¬ ((ℓ : ℤ) ∣ (q : ℤ) * affineValue p q)) →
    Set.Infinite {q : ℕ | Nat.Prime q ∧ Nat.Prime (affineValue p q).toNat}

theorem main :
    (∀ p q : ℕ, Nat.Prime p → Odd p → Eligible p q →
      IsTerm (p * q * thirdFactor p q)) ∧
    (DicksonForForms → ∀ p : ℕ, Nat.Prime p → Odd p →
      Set.Infinite {k : ℕ |
        IsTerm k ∧ ∃ q : ℕ, Eligible p q ∧ k = p * q * thirdFactor p q}) := by
  sorry

end OMA.S_oeis_a308643
