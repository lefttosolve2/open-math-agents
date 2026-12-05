import Mathlib

/-!
# A337065: Infinite sum of the prime numbers, compacted (see the Comments line for an explanation).

Source: https://oeis.org/A337065
Credit: @King-ty

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a337065

/-- The `i`-th prime, with zero-based indexing. -/
noncomputable def primeAt (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime i

/-- The sum of `l` consecutive primes starting at zero-based prime index `s`. -/
noncomputable def intervalSum (s l : ℕ) : ℕ :=
  ∑ i ∈ Finset.range l, primeAt (s + i)

/-- `(s, l)` is the unique representation of `m` as a sum of at least two consecutive primes. -/
def UniqueRepresentation (m s l : ℕ) : Prop :=
  2 ≤ l ∧ intervalSum s l = m ∧
    ∀ s' l' : ℕ, 2 ≤ l' → intervalSum s' l' = m → s' = s ∧ l' = l

/-- The primes occurring in a consecutive-prime interval. -/
def primeSupport (s l : ℕ) : Set ℕ :=
  {p | ∃ i : ℕ, i < l ∧ p = primeAt (s + i)}

/-- The primes used by the terms before position `n`. -/
def usedBefore (start length : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  {p | ∃ k : ℕ, k < n ∧ p ∈ primeSupport (start k) (length k)}

/-- A possible `n`-th compacted term, given all the preceding terms and their intervals. -/
def IsCandidate (a start length : ℕ → ℕ) (n m s l : ℕ) : Prop :=
  0 < m ∧ UniqueRepresentation m s l ∧
    (∀ k : ℕ, k < n →
      m ≠ a k ∧ Disjoint (primeSupport s l) (primeSupport (start k) (length k))) ∧
    ∃ i : ℕ, primeAt i ∈ primeSupport s l ∧
      ∀ j : ℕ, j < i → primeAt j ∈ usedBefore start length n

/-- The lexicographically earliest compacting sequence exists, never terminates, and uses every prime. -/
theorem main :
    ∃ a start length : ℕ → ℕ,
      (∀ n : ℕ, IsCandidate a start length n (a n) (start n) (length n)) ∧
      (∀ n m s l : ℕ, IsCandidate a start length n m s l → a n ≤ m) ∧
      (∀ p : ℕ, p.Prime → ∃ n : ℕ, p ∈ primeSupport (start n) (length n)) := by
  sorry

end OMA.S_oeis_a337065

