import Mathlib

/-!
# A073846: a(1) = 1; thereafter, every even-indexed term is prime and every odd-indexed term is composite.

Source: https://oeis.org/A073846
Credit: @liuling023

The proposition stated below is the conjecture in Chayim Lowen's comment of Aug 12 2015 on
https://oeis.org/A073846; the comment reads, verbatim (elisions marked ...):

  Consider f(n,k) = a(f(n,k-1)) with f(n,0) = n. ... Let us denote the sequence {f(n,i)} for
  integers i by R#(n). ... These sequences can only behave in one of two ways. They can either be
  periodic with f(n,m) = f(n,0) for some m, or they can include infinitely many distinct values.
  Here is the behavior of R#(n) for n<=100:

  * R#(1), R#(2) and R#(9) are 1-cycles.
  * R#(3), R#(5), R#(7), R#(10) and R#(12) are 2-cycles.
  * R#(14), R#(62) and R#(84) are 3-cycles.
  * R#(92) is a 6-cycle.
  * R#(18) is a 22-cycle.
  * R#(34) (A261314) has been checked up to f(34,86) = 1091595086717, R#(42) up to
    f(42,108) = 106838266736, R#(50) up to f(50,98) = 1078406742163, R#(60) up to
    f(60,80) = 765456394363, R#(74) up to f(74,78) = 687059343029, R#(82) up to
    f(82,75) = 682580868743 R#(86) up to f(86,74) = 182831963148, R#(88) up to
    f(88,66) = 719074799059, and R#(98) up to f(98,88) = 641383978721
    without repeated values. Hence, their periods are either extremely large or nonexistent
    (infinite). I conjecture that the latter is the case.

  For all other n<=100, a(n) is included in one of the above sequences. (End)

Note on the source text: the copy of this comment on the task page is cut off at 600 characters,
in the middle of the check data right after the text `f(34,`; the sentence `I conjecture that the
latter is the case` exists only on the OEIS page, which is the authoritative source (see the
brief: read the source page in full). That sentence is the only proposition stated there, and it is
what `main` states.

Reading: `f(n,m) = f(n,0) for some m` defines what it means for R#(n) to be periodic, so the
conjecture is that the nine orbits starting at 34, 42, 50, 60, 74, 82, 86, 88, 98 are not
periodic: no positive iterate of `a` returns to its starting point. Since `a` is a permutation of
the positive integers (the two OEIS formulas below enumerate the primes and the nonprimes, which
partition the positive integers after the exceptional a(1) = 1), this is the same as R#(n)
containing infinitely many distinct values, the alternative the comment states; the checked
iterates above are precisely the statement that the first 66 to 108 values are all distinct.
-/

namespace OMA.S_oeis_a073846

/-- A000040: the `k`-th prime, indexed from `0` (`nthPrime 0 = 2`, `nthPrime 1 = 3`,
`nthPrime 2 = 5`). -/
noncomputable def nthPrime (k : ℕ) : ℕ := Nat.nth Nat.Prime k

/-- A018252: the `k`-th nonprime, indexed from `0`: `1` together with the composite numbers, i.e.
`nthNonprime 0 = 1`, `nthNonprime 1 = 4`, `nthNonprime 2 = 6`, `nthNonprime 3 = 8`. -/
noncomputable def nthNonprime (k : ℕ) : ℕ := Nat.nth (fun m => 0 < m ∧ ¬ m.Prime) k

/-- A073846: the interleaving of the nonprimes and the primes given by the OEIS formulas
`a(2n-1) = A018252(n)` and `a(2n) = A000040(n)`, i.e.
`a 1 = 1, a 2 = 2, a 3 = 4, a 4 = 3, a 5 = 6, a 6 = 5, a 7 = 8, a 8 = 7, a 9 = 9, a 10 = 11,
a 11 = 10, a 12 = 13, ...`; it is a permutation of the positive integers, with the primes at the
even indices and the composites at the odd indices above 1, as the entry name says. The sequence is
1-indexed in OEIS, so the value `a 0 = 0` is junk and is never used below. -/
noncomputable def A073846 (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n % 2 = 1 then nthNonprime (n / 2) else nthPrime (n / 2 - 1)

/-- The nine starting points whose orbits Lowen checked (up to the iterates quoted in the header)
and conjectured to be infinite: 34, 42, 50, 60, 74, 82, 86, 88 and 98. -/
def rockets : Finset ℕ := {34, 42, 50, 60, 74, 82, 86, 88, 98}

/-- Lowen's conjecture (OEIS A073846, comment of Aug 12 2015): for each of the nine starting points
`n` in `rockets`, the orbit R#(n) is not periodic. Written as the comment writes it, there is no
`m > 0` with `f(n,m) = f(n,0)`, i.e. no positive iterate of `a` returns to `n`. -/
theorem main : ∀ n ∈ rockets, ∀ m : ℕ, 0 < m → (A073846^[m]) n ≠ n := by
  sorry

end OMA.S_oeis_a073846
