import OMAReductions.R_oeis_a380290_R1
import Mathlib

/-!
# Step `oeis-a380290.R1.H2.R1`: split the exponent `r = 1` from `r ≥ 2`

`H2` of that reduction is a divisibility statement for the successive `p`-adic differences of the sequence:

    ∀ p n r, p.Prime → 7 ≤ p → 1 ≤ n → 1 ≤ r →
      ∃ z : ℤ, a (n * p^r) - a (n * p^(r-1)) = (p : ℚ)^(3r) * (z : ℚ)

The split is by `r = 1` versus `r ≥ 2`, which separates the **base** of the induction on `r` from its **step**:

* `H1` — `r = 1`: the claim concerns the first difference `a (n·p) - a n`, and the bound is `p^3`. This is the
  seed case, provable from the sequence's defining relation at a single prime together with the hypothesis
  `7 ≤ p`.
* `H2` — `r ≥ 2`: the claim concerns the difference between two successive `p`-power multiples, with bound
  `p^(3r)`. This is the propagation case, where the `r = 1` statement (or a rescaled copy of it) is what makes the
  step go through; `r - 1` is itself `≥ 1`, so the shape of the statement is available at the previous level.

The branches are exhaustive and decidable, and they correspond to a genuine division of labour: the base case is a
single evaluation, the step must relate two adjacent levels. `main` supplies the case by `by_cases` on `r = 1`.
-/

-- Reduction oeis-a380290.R1.H2.R1 of step oeis-a380290.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a380290_R1_H2_R1

open OMA.S_oeis_a380290
open PowerSeries

/-- The base case `r = 1`. -/
def H1 : Prop :=
  ∀ p n r : ℕ, p.Prime → 7 ≤ p → 1 ≤ n → 1 ≤ r → r = 1 →
    ∃ z : ℤ, a (n * p ^ r) - a (n * p ^ (r - 1)) = ((p : ℚ) ^ (3 * r)) * (z : ℚ)

/-- The propagation case `r ≥ 2`. -/
def H2 : Prop :=
  ∀ p n r : ℕ, p.Prime → 7 ≤ p → 1 ≤ n → 1 ≤ r → r ≠ 1 →
    ∃ z : ℤ, a (n * p ^ r) - a (n * p ^ (r - 1)) = ((p : ℚ) ^ (3 * r)) * (z : ℚ)

theorem main : H1 → H2 → OMA.R_oeis_a380290_R1.H2 := by
  intro h1 h2 p n r hp h7 hn hr
  by_cases h : r = 1
  · exact h1 p n r hp h7 hn hr h
  · exact h2 p n r hp h7 hn hr h

end OMA.R_oeis_a380290_R1_H2_R1
