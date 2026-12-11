import OMAReductions.R_SkewesNumber_skewes_crossover_known_bounds_R2_H1_R1
import Mathlib

/-!
# Step `Skewes…R2.H1.R1.H2.R1`: halve the verified range `(10^10, 10^19]`

`H2` of that reduction is a finite θ-bound for large primes:

    ∀ p, p.Prime → 10^10 < p → p ≤ 10^19 → Chebyshev.theta p ≤ p

The range is the finite interval `(10^10, 10^19]`, so halving it at `p = 10^14` splits one verification into two:

* `H1` — `p ≤ 10^14` (the interval `(10^10, 10^14]`);
* `H2` — `10^14 < p ≤ 10^19` (the interval `(10^14, 10^19]`).

Both halves are nonempty, disjoint and exhaustive, and each is a materially smaller range — a factor of `10^4` and
`10^5` respectively. This is the same division the reduction itself uses at coarser granularity (its sibling step
`H1` covers `(10^5, 10^10]`), so the split is consistent with the file's own organisation: the whole `(10^5, 10^19]`
range is being covered by successive bounded verifications, of which this pair is one level.

`main` supplies the case by `by_cases`.
-/

-- Reduction SkewesNumber.skewes_crossover_known_bounds.R2.H1.R1.H2.R1 of step
-- SkewesNumber.skewes_crossover_known_bounds.R2.H1.R1.H2
-- Credit: @thread3d

namespace OMA.R_SkewesNumber_skewes_crossover_known_bounds_R2_H1_R1_H2_R1

/-- The lower half of the interval. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 10 ^ 10 < p → p ≤ 10 ^ 14 → Chebyshev.theta p ≤ p

/-- The upper half of the interval. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 10 ^ 14 < p → p ≤ 10 ^ 19 → Chebyshev.theta p ≤ p

theorem main : H1 → H2 → OMA.R_SkewesNumber_skewes_crossover_known_bounds_R2_H1_R1.H2 := by
  intro h1 h2 p hp hlo hhi
  by_cases h : p ≤ 10 ^ 14
  · exact h1 p hp hlo h
  · exact h2 p hp (by omega) hhi

end OMA.R_SkewesNumber_skewes_crossover_known_bounds_R2_H1_R1_H2_R1
