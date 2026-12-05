import Mathlib

/-!
# A205301: Last occurrence of n partitions in A204814.

Source: https://oeis.org/A205301
Credit: @King-ty

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a205301

/-- `m` is a bound from which the interval `(x / 2, x]` contains at least `n` primes. -/
def ramanujanBound (n m : ℕ) : Prop :=
  ∀ x : ℝ, (m : ℝ) ≤ x →
    n ≤ Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting ⌊x / 2⌋₊

/-- The `n`-th Ramanujan prime is the least such bound (A104272, indexed from `n = 1`). -/
def IsRamanujanPrime (r : ℕ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ IsLeast {m : ℕ | ramanujanBound n m} r

/-- The number of unordered decompositions of `2 * k` into two Ramanujan primes (A204814). -/
noncomputable def decompositionCount (k : ℕ) : ℕ :=
  {pq : ℕ × ℕ | IsRamanujanPrime pq.1 ∧ IsRamanujanPrime pq.2 ∧
    pq.1 ≤ pq.2 ∧ pq.1 + pq.2 = 2 * k}.ncard

/-- Every decomposition count has a last occurrence in A204814, and these positions strictly increase. -/
theorem main :
    ∃ a : ℕ → ℕ,
      (∀ n : ℕ, IsGreatest {k : ℕ | decompositionCount k = n} (a n)) ∧
      StrictMono a := by
  sorry

end OMA.S_oeis_a205301

