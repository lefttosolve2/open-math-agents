import Mathlib

/-!
# A229086: binary concatenation of divisors that is a palindrome

Source: https://oeis.org/A229086 (comment in the entry). Credit: @mjkang-estrella

A229086 lists the numbers `k` such that the concatenation of the divisors of `k` written in
base 2 is a palindromic number (A182621 gives the concatenation); e.g. `103` is a term since
`1` followed by `1100111` gives `11100111`. All terms up to `8191` are `1` and primes, and the
first `48` terms after `1` coincide with A161387, the primes `p` such that `(p-1)/2` is an
(odd) binary palindrome. The entry states the conjecture: a(n) for n > 1 is not equal to
A161387, and the sequence also contains composites.

Encoding. The base-2 representation of `d` is `(Nat.digits 2 d).reverse` (most significant
digit first, no leading zeros), the divisors are taken in increasing order
(`(Nat.divisors k).sort (· ≤ ·)`), and the concatenation is the list of all their binary digits
in that order; it is palindromic when it equals its reverse. Terms are positive (`k = 0` has no
divisors). A161387 is the set of primes `p` with `(p-1)/2` odd and equal to the reverse of its
binary digits. Both A229086 (after its first term `1`) and A161387 list their elements in
increasing order, so "a(n) for n > 1 is not equal to A161387" says that the two sets differ:
`{k | k is a term, k > 1} ≠ A161387`. "Contains composites" says that some term `k > 1` is not
prime. `main` is the conjunction of the two parts.
-/

namespace OMA.S_oeis_a229086

/-- The binary representation of `d`, most significant digit first. -/
def binDigits (d : ℕ) : List ℕ := (Nat.digits 2 d).reverse

/-- The concatenation of the divisors of `k`, in increasing order, written in base 2
(A182621). -/
def divisorBinConcat (k : ℕ) : List ℕ :=
  ((Nat.divisors k).sort (· ≤ ·)).flatMap binDigits

/-- Terms of A229086: positive `k` whose divisor concatenation in base 2 is a palindrome. -/
def IsTerm (k : ℕ) : Prop :=
  0 < k ∧ (divisorBinConcat k).reverse = divisorBinConcat k

/-- Terms of A161387: primes `p` such that `(p-1)/2` is an odd binary palindrome. -/
def IsA161387 (p : ℕ) : Prop :=
  p.Prime ∧ Odd ((p - 1) / 2) ∧ binDigits ((p - 1) / 2) = Nat.digits 2 ((p - 1) / 2)

/-- The conjecture in OEIS A229086: the terms after the first are not the sequence A161387,
and some term is composite. -/
theorem main :
    {k : ℕ | IsTerm k ∧ 1 < k} ≠ {p : ℕ | IsA161387 p} ∧
    ∃ k : ℕ, IsTerm k ∧ 1 < k ∧ ¬ k.Prime := by
  sorry

end OMA.S_oeis_a229086
