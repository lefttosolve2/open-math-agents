import FormalConjectures.Wikipedia.WieferichPrime

open WieferichPrime

-- Reduction WieferichPrime.exists_isWieferichPrimeBase_47.R1
-- Credit: @DiscoCharlie

namespace OMA.R_WieferichPrime_exists_isWieferichPrimeBase_47_R1

/--
Structural equivalence for Wieferich primes to base $47$: any such prime satisfies $p \ge 23$ and
$p \ne 47$, is a Wieferich prime to every power $47^k$, and satisfies the half-exponent splitting
$47^{(p-1)/2} \equiv \pm 1 \pmod{p^2}$.
-/
def H1 : Prop :=
  (∃ p : ℕ, IsWieferichPrimeBase 47 p) ↔
  (∃ p : ℕ, p.Prime ∧ 23 ≤ p ∧ p ≠ 47 ∧
    (∀ k : ℕ, IsWieferichPrimeBase (47 ^ k) p) ∧
    (p ^ 2 ∣ 47 ^ ((p - 1) / 2) - 1 ∨ p ^ 2 ∣ 47 ^ ((p - 1) / 2) + 1))

/--
Remaining open conjecture: there exists a prime $p \ge 23$ with $p \ne 47$ that is a Wieferich
prime to every power $47^k$ and satisfies $47^{(p-1)/2} \equiv \pm 1 \pmod{p^2}$.
-/
def H2 : Prop :=
  ∃ p : ℕ, p.Prime ∧ 23 ≤ p ∧ p ≠ 47 ∧
    (∀ k : ℕ, IsWieferichPrimeBase (47 ^ k) p) ∧
    (p ^ 2 ∣ 47 ^ ((p - 1) / 2) - 1 ∨ p ^ 2 ∣ 47 ^ ((p - 1) / 2) + 1)

theorem main : H1 → H2 → type_of% @WieferichPrime.exists_isWieferichPrimeBase_47 :=
  fun h1 h2 => h1.mpr h2

end OMA.R_WieferichPrime_exists_isWieferichPrimeBase_47_R1
