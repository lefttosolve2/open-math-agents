import Mathlib

/-!
# A337065: Infinite sum of the prime numbers, compacted (see the Comments line for an explanation).

Source: https://oeis.org/A337065
Credit: @SirMacke

OEIS A337065 (Eric Angelini and Jean-Marc Falcoz), offset 1, data 5, 12, 24, 59, 97, 84, 159, ...
Comments: "If the successive terms of the present sequence are expressed as the sum of k>1
consecutive primes in only one way and added, the end result will be 2 + 3 + 5 + 7 + 11 + 13 + 17
+ 19 + 23 + ... (conjectured to extend ad infinitum). This is the lexicographically earliest
sequence of distinct positive terms with this property."
R. J. Mathar's comment: "a(n) is the smallest term of A084146 such that the set of prime parts of
a(n) has (i) no primes in common with the union of the prime parts of a(1), ..., a(n-1) and (ii)
contains the smallest prime excluded in the union of the prime parts of a(1), ..., a(n-1)."
Examples: 5 = 2+3, 12 = 5+7, 24 = 11+13, 59 = 17+19+23 (not 36 = 17+19, because also
36 = 5+7+11+13), 97 = 29+31+37, 84 = 41+43.

Formalization. Primes are indexed from 0 (`Nat.nth Nat.Prime 0 = 2`). `blockSum i k` is the sum of
the `k` consecutive primes starting with the prime of index `i`. `UniqueRep N` says that `N` is a
sum of `k > 1` consecutive primes in exactly one way (A084146).

The sequence cuts the primes 2, 3, 5, 7, ... into consecutive blocks: the first block starts at 2,
each block starts right after the previous one, has at least two primes, and is the shortest block
whose sum (the term of the sequence) satisfies `UniqueRep`. (The block containing the smallest
unused prime and disjoint from the earlier blocks must start at that prime, and block sums grow
with the length, so the smallest admissible term is the sum of the shortest admissible block.
Distinctness of the terms is automatic from the uniqueness of the representations.)
With `b n` the index of the first prime of block number `n` (0-indexed), a(n+1) =
`blockSum (b n) (b (n+1) - b n)`.

The conjecture ("conjectured to extend ad infinitum") is that this greedy construction never gets
stuck, i.e. that the infinite sequence of block boundaries exists.
-/

namespace OMA.S_oeis_a337065

/-- Sum of the `k` consecutive primes starting with the prime of index `i` (index 0 is the prime 2). -/
noncomputable def blockSum (i k : ℕ) : ℕ := ∑ j ∈ Finset.range k, Nat.nth Nat.Prime (i + j)

/-- `N` is the sum of `k > 1` consecutive primes in exactly one way (A084146). -/
def UniqueRep (N : ℕ) : Prop := ∃! q : ℕ × ℕ, 1 < q.2 ∧ blockSum q.1 q.2 = N

theorem main : ∃ b : ℕ → ℕ, b 0 = 0 ∧
    ∀ n : ℕ, IsLeast {m : ℕ | b n + 2 ≤ m ∧ UniqueRep (blockSum (b n) (m - b n))} (b (n + 1)) := by
  sorry

end OMA.S_oeis_a337065
