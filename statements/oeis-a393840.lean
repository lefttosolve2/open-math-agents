import Mathlib

/-!
# A393840: Number of prime factors of the form k*2^A228845(n) + 1 (with k odd) that divide the Fermat number 2^(2^n) + 1.

Source: https://oeis.org/A393840 (OEIS Foundation, CC BY-SA 4.0)
Credit: @semyonfox

Offset 0. The comments of A393840 (Arkadiusz Wesolowski, Apr 2026) carry two conjectures:

*Conjecture 1: the sequence is not monotonic.*

*Conjecture 2: if A046052(n) = 2*m for some integer m > 1, then a(n) + 1 < A046052(n).*

`main` is their conjunction.

Definitions used:
* F(n) = 2^(2^n) + 1 is Mathlib's `Nat.fermatNumber n`.
* A228845(n) (https://oeis.org/A228845): the least m such that (2k+1)*2^m + 1 is a prime factor of
  F(n) for some k. Every F(n) has a prime factor, so the set is nonempty and `sInf` is its least
  element.
* A046052(n) (https://oeis.org/A046052): the number of prime factors of F(n). That entry says that
  factors are counted with multiplicity: `(Nat.primeFactorsList (Nat.fermatNumber n)).length`.
* a(n): the number of prime factors p of F(n) with p = k*2^A228845(n) + 1 for an odd k.

Readings chosen:
* a(n) counts prime factors with multiplicity, like A046052, which Conjecture 2 compares it with.
  The two readings agree whenever F(n) is squarefree, and no square prime factor of a Fermat number
  is known.
* *Not monotonic* is read as neither monotone nondecreasing nor monotone nonincreasing. Since
  a(0) = 1 < 2 = a(5), the second half holds, so Conjecture 1 amounts to a(n+1) < a(n) for some n.

Numerical check (Python, factoring F(0), ..., F(6)): A228845 = 1, 2, 4, 8, 16, 7, 8 and
a = 1, 1, 1, 1, 1, 2, 2, the start of the DATA of both entries.
-/

namespace OMA.S_oeis_a393840

/-- A046052(n): the number of prime factors of the Fermat number F(n), with multiplicity. -/
def A046052 (n : ℕ) : ℕ :=
  (Nat.primeFactorsList (Nat.fermatNumber n)).length

/-- A228845(n): the least m such that (2k+1)*2^m + 1 is a prime factor of F(n). -/
noncomputable def A228845 (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ k : ℕ, (2 * k + 1) * 2 ^ m + 1 ∈ Nat.primeFactors (Nat.fermatNumber n)}

/-- A393840(n): the number of prime factors of F(n) (with multiplicity) of the form
k*2^A228845(n) + 1 with k odd. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact ((Nat.primeFactorsList (Nat.fermatNumber n)).filter
    (fun p => decide (∃ k : ℕ, Odd k ∧ p = k * 2 ^ A228845 n + 1))).length

/-- Conjectures 1 and 2 of A393840. -/
theorem main :
    (¬ Monotone a ∧ ¬ Antitone a) ∧
      ∀ n m : ℕ, A046052 n = 2 * m → 1 < m → a n + 1 < A046052 n := by
  sorry

end OMA.S_oeis_a393840
