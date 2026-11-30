import Mathlib

/-!
# A195329: records of the least n-gap prime, conjecturally all lesser twins

Source: https://oeis.org/A195329
Credit: @synrize

The entry A195325 is defined as follows: a(n) is the least prime p for which
there is no prime between n*p and n*q, where q is the next prime after p.  It
begins

  2, 59, 71, 29, 59, 149, 191, 641, 149, 347, 809, 461, 3371, ...

The entry A195329 consists of the records of A195325:

  2, 59, 71, 149, 191, 641, 809, 3371, 5849, ...

and it records the open problem:

  The sequence is infinite.  Conjecture.  For n >= 2, all terms are in A001359
  (lesser of twin primes).  This conjecture (weaker than the conjecture in
  comment to A195325) also implies the twin prime conjecture.

This is the statement formalised here.

Reading of the source (conventions made explicit):
* The index n of A195325 is the multiplier in n*p and n*q, and it starts at 1,
  as in the entry (a(1) = 2, a(2) = 59).  The sequence below is indexed from 0,
  so gapPrime 0 is A195325(1).
* A record of A195325 is a term which is strictly larger than all previous
  terms; the first term is a record.
* A001359, the lesser of twin primes, is the set of primes p such that p + 2 is
  also prime.
* The conjecture is about the terms of A195329 from the second one on.  The
  first term, 2, is not a lesser twin prime, which is why it is excluded.

The data was checked by direct computation: the definition above reproduces the
first 16 terms of A195325 exactly, its records up to that point are
2, 59, 71, 149, 191, 641, 809, 3371 (the first eight terms of A195329), and all
of them except 2 satisfy that p + 2 is prime.

The definition of gapPrime uses the infimum of the set of admissible primes; if
that set were empty the value would be 0.  The entry states that such a prime
always exists, so under that fact the definition is the least admissible prime.
-/

namespace OMA.S_oeis_a195329

/-- The least prime strictly larger than `p`. -/
noncomputable def nxt (p : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (p + 1))

/-- There is no prime strictly between `n * p` and `n * q`, where `q` is the
least prime larger than `p`. -/
def IsGapPrime (n p : ℕ) : Prop :=
  p.Prime ∧ ∀ r : ℕ, n * p < r → r < n * nxt p → ¬ r.Prime

/-- The least prime `p` such that there is no prime strictly between `n * p` and
`n * q`, where `q` is the least prime larger than `p` (the entry A195325). -/
noncomputable def gapPrime (n : ℕ) : ℕ := sInf {p : ℕ | IsGapPrime n p}

/-- `p` is a record value of the sequence A195325, i.e. a term of A195329. -/
def IsRecordValue (p : ℕ) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ gapPrime n = p ∧ ∀ m : ℕ, 1 ≤ m → m < n → gapPrime m < p

/-- A195329, conjecture: every term of the sequence of records of A195325 except
the initial 2 is a lesser twin prime. -/
theorem main : ∀ p : ℕ, IsRecordValue p → p ≠ 2 → (p + 2).Prime := by
  sorry

end OMA.S_oeis_a195329
