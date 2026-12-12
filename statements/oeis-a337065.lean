import Mathlib

/-!
# A337065: Infinite sum of the prime numbers, compacted (see the Comments line for an explanation).

Source: https://oeis.org/A337065
Credit: @science-prince

Partition the prime numbers, in their usual increasing order (2, 3, 5, 7, 11, ...),
into adjacent blocks of length at least two. A block is eligible if its sum belongs to
A084146, meaning it has exactly one representation as a sum of two or more consecutive
primes. At each step, choose the shortest eligible block starting at the smallest prime
not yet used (equivalently, the smallest such sum, since the block sum increases strictly
with its length; distinctness of terms follows automatically from unique representability
and disjointness of blocks). The conjecture is that this greedy process extends ad infinitum.
-/

namespace OMA.S_oeis_a337065

/-- The sum of `len` consecutive primes starting at the `start`-th prime (0-indexed, so
`Nat.nth Nat.Prime 0 = 2`). -/
noncomputable def primeBlockSum (start len : ℕ) : ℕ :=
  (Finset.range len).sum fun j => Nat.nth Nat.Prime (start + j)

/-- Membership in OEIS A084146: `m` has exactly one representation as a sum of two or more
consecutive primes. -/
def HasUniquePrimeBlockSum (m : ℕ) : Prop :=
  ∃! block : ℕ × ℕ, 2 ≤ block.2 ∧ primeBlockSum block.1 block.2 = m

/-- The greedy decomposition of the primes into adjacent blocks whose sums lie in A084146
continues indefinitely. -/
theorem main :
    ∃ start : ℕ → ℕ, start 0 = 0 ∧
      ∀ n : ℕ, ∃ len : ℕ,
        IsLeast {l : ℕ | 2 ≤ l ∧ HasUniquePrimeBlockSum (primeBlockSum (start n) l)} len ∧
        start (n + 1) = start n + len := by
  sorry

end OMA.S_oeis_a337065
