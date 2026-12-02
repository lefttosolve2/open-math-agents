import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Bounds.Defs

namespace OMA.S_oeis_a399821

/-- The length `k` is attained by an increasing admissible tuple with gaps
at most `gap`. Admissibility excludes a residue class for every prime. -/
def IsAdmissibleLength (gap k : ℕ) : Prop :=
  ∃ a : Fin k → ℕ, StrictMono a ∧
    (∀ i j : Fin k, i.val + 1 = j.val → a j - a i ≤ gap) ∧
    (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ i : Fin k, a i % p ≠ r)

/-- The gap after the prime with zero-based index `m`. -/
noncomputable def primeGap (m : ℕ) : ℕ :=
  Nat.nth Nat.Prime (m + 1) - Nat.nth Nat.Prime m

/-- A maximal cluster of `k` primes starting at index `m`. -/
def IsPrimeCluster (gap m k : ℕ) : Prop :=
  0 < k ∧
  (∀ i : ℕ, i + 1 < k → primeGap (m + i) ≤ gap) ∧
  (0 < m → gap < primeGap (m - 1)) ∧ gap < primeGap (m + k - 1)

/-- Infinitely many maximal prime clusters achieve the admissible bound
for each gap limit `2*n`. Source https://oeis.org/A399821 -/
theorem main :
    ∀ n : ℕ, ∃ k : ℕ, IsGreatest {k' : ℕ | IsAdmissibleLength (2 * n) k'} k ∧
      ∀ B : ℕ, ∃ m : ℕ, B < m ∧ IsPrimeCluster (2 * n) m k := by
  sorry

end OMA.S_oeis_a399821
