import Mathlib

/-!
# A399821: Maximum number of elements in an admissible tuple with consecutive gaps at most 2n.

Source: https://oeis.org/A399821
Credit: @SirMacke

Formalizes the conjecture recorded in the comments of OEIS A399821 (Jwalin Bhatt, Oct 22 2026):
"An admissible tuple misses at least one residue class modulo every prime. This gives an eventual
upper bound for the number of primes in a cluster with gaps at most 2n. The Hardy-Littlewood
prime-tuples conjecture predicts infinitely many clusters attaining the bound."
The statement is the predicted fact itself: for every n there are infinitely many clusters of
primes with gaps at most 2n that contain exactly a(n) primes.

Conventions:
* A tuple is a finite set of natural numbers (admissibility and gaps are translation invariant).
  `Admissible S`: for every prime p some residue class modulo p contains no element of S.
* `GapsLE d S`: consecutive elements of S (in increasing order) differ by at most d, i.e. every
  element of S that is not the largest has a larger element of S at distance at most d.
* `a n` (offset 0, data 1, 2, 6, 19, 41, 75, ...) is the maximum size of an admissible tuple with
  consecutive gaps at most 2n, as a supremum (`sSup`) over the natural numbers; the set of sizes is
  bounded, so the supremum is the maximum.
* A cluster with gaps at most 2n is a finite set of primes with `GapsLE (2 * n)`. Clusters are not
  required to be maximal runs of consecutive primes: a set of primes with gaps at most 2n lies in a
  maximal such run, and by the eventual upper bound all but finitely many runs have at most a(n)
  primes, so both readings give the same statement.
* For n = 1 the statement is the twin prime conjecture (a(1) = 2).
-/

namespace OMA.S_oeis_a399821

/-- For every prime p, some residue class modulo p contains no element of S. -/
def Admissible (S : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r : ZMod p, ∀ x ∈ S, (x : ZMod p) ≠ r

/-- Consecutive elements of S differ by at most d. -/
def GapsLE (d : ℕ) (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, (∃ y ∈ S, x < y) → ∃ y ∈ S, x < y ∧ y ≤ x + d

/-- A399821: maximum number of elements in an admissible tuple with consecutive gaps at most 2n. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset ℕ, Admissible S ∧ GapsLE (2 * n) S ∧ S.card = k}

/-- The prediction recorded in A399821: infinitely many prime clusters with gaps at most 2n
attain the bound a(n). -/
theorem main :
    ∀ n : ℕ, Set.Infinite
      {S : Finset ℕ | (∀ p ∈ S, Nat.Prime p) ∧ GapsLE (2 * n) S ∧ S.card = a n} := by
  sorry

end OMA.S_oeis_a399821
