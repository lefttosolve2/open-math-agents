import Mathlib

/-!
# A292217: Conjectured list of numbers in increasing order that belong to sociable cycles of length greater than 2 in which the sum of the cycle is divisible by 10.

Source: https://oeis.org/A292217
Credit: @SirMacke

The entry comments:

  Up to the known 1593 sociable number cycles, 96.1% of the sociable number cycles satisfy this
  condition (up to the first 10 sociable number cycles: 40%; up to the first 100 sociable number
  cycles: 77%; ...). So the conjecture here is that as the number of sociable number cycles
  increases, the percentage of the sums of the sociable number cycles divisible by 10
  approaches 100%.

Conventions:
* `s n` is the sum of the proper divisors of `n` (the aliquot map).
* A sociable cycle (of length greater than 2, as in the title; amicable pairs and perfect numbers
  are excluded) is a cycle of `s` of length `> 2`.  Each cycle is represented by its smallest
  member, and the cycles are ordered by smallest member (the usual order of "the first N
  sociable cycles").
* `cycles N` is the number of sociable cycles whose smallest member is `≤ N`, and `good N` is the
  number of those whose sum is divisible by 10.  The conjecture is that the proportion
  `good N / cycles N` tends to 1.  (As in the source, "as the number of sociable number cycles
  increases" presupposes that there are infinitely many cycles: the cycle of 12496 has sum
  71506, so the limit could not be 1 if there were only finitely many.)
-/

namespace OMA.S_oeis_a292217

/-- The aliquot map: the sum of the proper divisors of `n`. -/
def s (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

/-- `n` is the smallest member of a sociable cycle of length greater than 2: its minimal period
under `s` exceeds 2 (in particular `n` is periodic) and no iterate is smaller than `n`. -/
def IsCycleMin (n : ℕ) : Prop :=
  2 < Function.minimalPeriod s n ∧ ∀ i : ℕ, n ≤ s^[i] n

/-- The sum of the members of the cycle of `n`. -/
noncomputable def cycleSum (n : ℕ) : ℕ := ∑ i ∈ Finset.range (Function.minimalPeriod s n), s^[i] n

/-- The number of sociable cycles (length `> 2`) whose smallest member is at most `N`. -/
noncomputable def cycles (N : ℕ) : ℕ := {n : ℕ | n ≤ N ∧ IsCycleMin n}.ncard

/-- The number of those cycles whose sum is divisible by 10. -/
noncomputable def good (N : ℕ) : ℕ := {n : ℕ | n ≤ N ∧ IsCycleMin n ∧ 10 ∣ cycleSum n}.ncard

theorem main :
    Filter.Tendsto (fun N : ℕ => (good N : ℝ) / (cycles N : ℝ)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a292217
