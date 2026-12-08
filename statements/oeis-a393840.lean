import Mathlib

/-!
# A393840: Number of prime factors of the form k*2^A228845(n) + 1 (with k odd) that divide the Fermat number 2^(2^n) + 1.

Source: https://oeis.org/A393840
Credit: @minimumnz

The entry (offset 0, data 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 4) states two conjectures:

* Conjecture 1: the sequence is not monotonic.
* Conjecture 2: if A046052(n) = 2*m for some integer m > 1, then a(n) + 1 < A046052(n).

Definitions. `F n = 2^(2^n) + 1` is `Nat.fermatNumber n`. A228845(n) is the least `m` such that
`(2k+1)*2^m + 1` is a prime factor of `F n` for some `k`. A393840(n) counts the primes `p`
dividing `F n` of the form `k*2^A228845(n) + 1` with `k` odd. These are counted as distinct
primes (the primes that divide `F n`). Counting with multiplicity gives the same values as long
as Fermat numbers are squarefree, which is not known. A046052(n) is the number of prime factors
of `F n` counted with multiplicity, as that entry states: `ArithmeticFunction.cardFactors`.

Not monotonic is `¬ Monotone a`, as a function `ℕ → ℕ` from offset 0. Since a(4) = 1 < 2 = a(5)
the sequence is not antitone, so this says some later term is smaller than an earlier one.
-/

namespace OMA.S_oeis_a393840

/-- A228845(n): the least `m` such that `(2k+1)*2^m + 1` is a prime factor of `F n`. -/
noncomputable def A228845 (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ p k : ℕ, p.Prime ∧ p ∣ Nat.fermatNumber n ∧ p = (2 * k + 1) * 2 ^ m + 1}

open scoped Classical in
/-- A393840(n): the number of primes dividing `F n` of the form `k*2^A228845(n) + 1` with `k` odd. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Nat.fermatNumber n).primeFactors.filter fun p =>
    ∃ k : ℕ, p = (2 * k + 1) * 2 ^ A228845 n + 1).card

/-- A046052(n): the number of prime factors of `F n`, counted with multiplicity. -/
def A046052 (n : ℕ) : ℕ :=
  ArithmeticFunction.cardFactors (Nat.fermatNumber n)

/-- Conjecture 1 and Conjecture 2 of A393840. -/
theorem main :
    ¬ Monotone a ∧
      ∀ n : ℕ, (∃ m : ℕ, 1 < m ∧ A046052 n = 2 * m) → a n + 1 < A046052 n := by
  sorry

end OMA.S_oeis_a393840
