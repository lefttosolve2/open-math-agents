import Mathlib

/-!
# A259672: Numbers k such that the greatest prime divisor of k+1 is the smallest prime that is larger than the greatest prime divisor of k.

Source: https://oeis.org/A259672 (OEIS Foundation, CC BY-SA 4.0)
Credit: @semyonfox

From the comments of A259672 (Michel Lagneau, 2015):

*Numbers k such that A006530(k+1) = A151800(A006530(k)).*

*The pairs of consecutive numbers in the sequence are (8, 9), (20, 21), (114, 115), (169, 170),
(2664, 2665), (46864, 46865), (914654, 914655), ...*

*Conjecturally, this subsequence is probably infinite.*

`main` states the conjecture: there are infinitely many k such that both k and k + 1 are terms
of A259672.

Conventions:
* A006530(n), the greatest prime divisor of n, is `n.primeFactors.sup id`. For n ≥ 2 this is the
  largest prime dividing n.
* A151800(p), the smallest prime larger than p, is the q with `IsLeast {r | r.Prime ∧ p < r} q`.
* Terms are k ≥ 2, as in the DATA (2, 8, 9, 20, 21, 24, ...) and the Mathematica program, which
  drops k = 1 (where A006530(1) = 1 is not a prime divisor). Whether k = 1 is a term does not
  change `main`, which is about infinitely many pairs.

Numerical check (Python, same definitions): the terms up to 3416 are exactly the DATA, and the
pairs (k, k + 1) of terms with k < 10^6 are (8, 9), (20, 21), (114, 115), (169, 170),
(2664, 2665), (46864, 46865), (914654, 914655), as listed.
-/

namespace OMA.S_oeis_a259672

/-- A006530(n): the greatest prime divisor of `n` (for `n ≥ 2`). -/
def gpf (n : ℕ) : ℕ := n.primeFactors.sup id

/-- `k` is a term of A259672: `k ≥ 2` and the greatest prime divisor of `k + 1` is the smallest
prime larger than the greatest prime divisor of `k`. -/
def IsTerm (k : ℕ) : Prop :=
  2 ≤ k ∧ IsLeast {r : ℕ | r.Prime ∧ gpf k < r} (gpf (k + 1))

/-- Conjecture in A259672: infinitely many k with both k and k + 1 in the sequence. -/
theorem main : {k : ℕ | IsTerm k ∧ IsTerm (k + 1)}.Infinite := by
  sorry

end OMA.S_oeis_a259672
