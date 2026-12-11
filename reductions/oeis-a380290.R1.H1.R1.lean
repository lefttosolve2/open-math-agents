import OMAReductions.R_oeis_a380290_R1
import Mathlib

/-!
# Step `oeis-a380290.R1.H1.R1`: split off the boundary prime `p = 7`

`H1` of that reduction is the single-prime divisibility statement

    ∀ p, p.Prime → 7 ≤ p → ∃ z : ℤ, a p - 1 = (p : ℚ)^3 * (z : ℚ)

The hypothesis pins the primes to those **at least `7`**, so the smallest admissible prime is exactly `7`. The split
is therefore by `p = 7` versus `7 < p`:

* `H1` — `p = 7`: a single evaluation of the sequence at one fixed prime, with bound `7^3 = 343`. It is the
  smallest instance and the one a computation can settle outright; no uniformity in `p` is required.
* `H2` — `7 < p`: the general case, where the divisibility must be established from the defining relation of `a`
  for an arbitrary admissible prime. This is where any argument using `p ≥ 11` (for instance the hypothesis `7 ≤ p`
  being strict, so that `p` is coprime to the small factors appearing in the sequence) actually lives.

The branches are exhaustive and decidable, and `p = 7` is genuinely special as the boundary of the admissible set —
the case a uniform-in-`p` argument typically cannot cover. `main` supplies the case by `by_cases`.
-/

-- Reduction oeis-a380290.R1.H1.R1 of step oeis-a380290.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a380290_R1_H1_R1

open OMA.S_oeis_a380290
open PowerSeries

/-- The boundary prime `p = 7`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → p = 7 → ∃ z : ℤ, a p - 1 = ((p : ℚ) ^ 3) * (z : ℚ)

/-- The admissible primes strictly above `7`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → p ≠ 7 → ∃ z : ℤ, a p - 1 = ((p : ℚ) ^ 3) * (z : ℚ)

theorem main : H1 → H2 → OMA.R_oeis_a380290_R1.H1 := by
  intro h1 h2 p hp h7
  by_cases h : p = 7
  · exact h1 p hp h7 h
  · exact h2 p hp h7 h

end OMA.R_oeis_a380290_R1_H1_R1
