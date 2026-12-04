import Mathlib

/-!
# A252838: Let A098550(n) be prime. If A098550(n+1) is even, then suppose A098550(n+3), A098550(n+5), ..., A098550(n+(2*r-1)) are also even,

Source: https://oeis.org/A252838
Credit: @bufoproover

The Yellowstone sequence A098550 is indexed from 1 and begins with 1, 2, 3.
At each later position it takes the least positive integer not used earlier
whose gcd with the term two positions back is greater than 1 and whose gcd
with the immediately preceding term is 1. ([oeis.org](https://oeis.org/A098550/internal))

For the nth prime occurrence, counting from 1 and including the occurrence
of 2, let i be its position in A098550. Inspect the terms at positions
i+1, i+3, i+5, and so on. If the first r of these terms are even and the
next is odd, then a(n) is that odd term at i+(2*r+1). The run has length
zero if the first inspected term is odd. A run endpoint is specified by
these conditions, not by assuming that the search for it terminates.

The conjecture in A252837 is that after a Yellowstone prime p at least 97
the run has a last even term and that term is twice the least prime
strictly greater than p. ([oeis.org](https://oeis.org/A252837))

If the conjecture in A252837 is true, then for every n at least 25,
a(n) = prime(n+1), where prime(k) is the kth prime in increasing order,
with prime(1) = 2. ([oeis.org](https://oeis.org/A000040))
-/

namespace OMA.S_oeis_a252838

def IsYellowstone (y : ℕ → ℕ) : Prop :=
  y 1 = 1 ∧ y 2 = 2 ∧ y 3 = 3 ∧
    ∀ i : ℕ, 4 ≤ i →
      IsLeast
        {m : ℕ | 0 < m ∧
          (∀ j : ℕ, 1 ≤ j → j < i → y j ≠ m) ∧
          1 < Nat.gcd m (y (i - 2)) ∧ Nat.gcd m (y (i - 1)) = 1}
        (y i)

def IsPrimeOccurrence (y : ℕ → ℕ) (n i : ℕ) : Prop :=
  1 ≤ i ∧ Nat.Prime (y i) ∧
    ((Finset.Ico 1 i).filter (fun j => Nat.Prime (y j))).card + 1 = n

def IsRunLength (y : ℕ → ℕ) (i r : ℕ) : Prop :=
  (∀ j : ℕ, j < r → Even (y (i + (2 * j + 1)))) ∧
    Odd (y (i + (2 * r + 1)))

def ConjectureA252837 (y : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → Nat.Prime (y i) → 97 ≤ y i →
    ∃ r q : ℕ, 0 < r ∧ IsRunLength y i r ∧
      IsLeast {p : ℕ | Nat.Prime p ∧ y i < p} q ∧
      y (i + (2 * r - 1)) = 2 * q

theorem main :
    ∀ y : ℕ → ℕ, IsYellowstone y → ConjectureA252837 y →
      ∀ n : ℕ, 25 ≤ n →
        ∃ i r : ℕ, IsPrimeOccurrence y n i ∧ IsRunLength y i r ∧
          y (i + (2 * r + 1)) = Nat.nth Nat.Prime n := by
  sorry

end OMA.S_oeis_a252838
