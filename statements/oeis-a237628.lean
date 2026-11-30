import Mathlib

/-!
# Minimal prime products covering an initial Goldbach interval

Source: https://oeis.org/A237628

A product with the required coverage exists exactly when every
even number from 6 to 2n is a sum of two primes. A least product
is squarefree, because repeated prime factors add no representations.
If it uses r primes, they yield at most r(r+1)/2 unordered pairs
including repeated primes.
-/

namespace OMA.S_oeis_a237628

def covers (n m : ℕ) : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ m ∧ q ∣ m ∧ p + q = 2 * k

def leastProduct (n m : ℕ) : Prop :=
  0 < m ∧ covers n m ∧ ∀ z : ℕ, 0 < z → covers n z → m ≤ z

theorem main :
    ∀ n : ℕ, 3 ≤ n →
      ((∃ m : ℕ, leastProduct n m) ↔
        ∀ k : ℕ, 3 ≤ k → k ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * k) ∧
      (∀ m : ℕ, leastProduct n m →
        Squarefree m ∧ (∀ p ∈ m.primeFactors, p ≤ 2 * n) ∧
        let r := m.primeFactors.card
        n - 2 ≤ r * (r + 1) / 2) := by
  sorry

end OMA.S_oeis_a237628
