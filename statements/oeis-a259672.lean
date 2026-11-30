import Mathlib

/-!
# A259672: the greatest prime divisor of k+1 is the next prime after that of k

Source: https://oeis.org/A259672
Credit: @synrize

The entry A259672 lists the positive integers k such that the greatest prime
divisor of k + 1 is the smallest prime that is larger than the greatest prime
divisor of k.  It begins

  2, 8, 9, 20, 21, 24, 77, 98, 114, 115, 125, 169, 170, 175, 363, ...

The entry records the following open problem.  The pairs of consecutive
integers that both belong to the sequence are

  (8, 9), (20, 21), (114, 115), (169, 170), (2664, 2665), (46864, 46865),
  (914654, 914655), ...

and the conjecture is that this subsequence of consecutive pairs is infinite.

Reading of the source (conventions made explicit):
* The greatest prime divisor of an integer n >= 2 is the largest element of the
  finite set of primes dividing n.  For n <= 1 we set it to 0; the entry starts
  at k = 2, so this convention is never used in the statement below.
* The smallest prime larger than a prime p is the least prime q with q > p.
* A pair of consecutive terms is a pair (k, k + 1) of consecutive integers such
  that both k and k + 1 belong to A259672.  The source lists such pairs and
  states that this subsequence is conjectured to be infinite; this is the
  statement formalised here.
* The condition 2 <= k removes the degenerate value k = 1: 1 has no prime
  divisor, and the entry itself begins at k = 2.

The numbers displayed above were checked by direct computation: the elements of
A259672 below 1000 are 2, 8, 9, 20, 21, 24, 77, 98, 114, 115, 125, 169, 170,
175, 363, 423, 464, 516, 530, 782, 832, 902, 961, and the consecutive pairs
below 100000 are exactly those at k = 8, 20, 114, 169, 2664, 46864.
-/

namespace OMA.S_oeis_a259672

/-- The greatest prime divisor of `n`, and `0` when `n` has no prime divisor. -/
def gpd (n : ℕ) : ℕ := n.primeFactors.sup id

/-- The least prime strictly larger than `p`. -/
noncomputable def nextPrime (p : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (p + 1))

/-- `k` belongs to A259672: the greatest prime divisor of `k + 1` is the least
prime that is larger than the greatest prime divisor of `k`. -/
def IsTerm (k : ℕ) : Prop := gpd (k + 1) = nextPrime (gpd k)

/-- A259672, comment: the pairs `k`, `k + 1` of consecutive integers that both
belong to the sequence are conjectured to be infinite in number. -/
theorem main : {k : ℕ | 2 ≤ k ∧ IsTerm k ∧ IsTerm (k + 1)}.Infinite := by
  sorry

end OMA.S_oeis_a259672
