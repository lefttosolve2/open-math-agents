import OMAReductions.R_OeisA7918_conjecture2_R1_H2_R1
import Mathlib

/-!
# Step `OeisA7918…R1.H2.R1.H1.R1`: split off the boundary prime `p = 11`

`H1` of that reduction asserts that for every prime `p` with `11 ≤ p < 4·10^18` and `p ≤ 3000` there is a prime in the
short interval above `p`:

    ∀ p, p.Prime → 11 ≤ p → p < 4·10^18 → p ≤ 3000 →
      ∃ q, q.Prime ∧ p < q ∧ (q : ℝ) < p + (log p)²

The hypothesis `11 ≤ p` makes `11` the smallest admissible prime, so the split is by `p = 11` versus `p > 11`:

* `H1` — `p = 11`: a **single finite search**: exhibit a prime `q` with `11 < q < 11 + (log 11)²`. Every quantity is
  concrete, and no uniformity in `p` is required.
* `H2` — `11 < p` (with `p ≤ 3000`): the general case, where the existence must be established for an arbitrary
  admissible prime below `3000` — this is the range in which a direct computation or the known verification for
  Legendre-type gaps applies, and where the `(log p)²` bound is genuinely used.

The branches are exhaustive and decidable, and `p = 11` is the boundary of the admissible set — the one case a
uniform-in-`p` argument does not cover. The conclusion's witness `q` is bound by `p`, not a free constant of the
statement, so no constant-combination arises and the glue is a plain case split. `main` supplies the case by
`by_cases`.
-/

-- Reduction OeisA7918.conjecture2.R1.H2.R1.H1.R1 of step OeisA7918.conjecture2.R1.H2.R1.H1
-- Credit: @thread3d

namespace OMA.R_OeisA7918_conjecture2_R1_H2_R1_H1_R1

/-- The boundary prime `p = 11`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p → p < 4 * 10 ^ 18 → p ≤ 3000 → p = 11 →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q : ℝ) < p + Real.log p ^ 2

/-- The admissible primes strictly above `11`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p → p < 4 * 10 ^ 18 → p ≤ 3000 → p ≠ 11 →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q : ℝ) < p + Real.log p ^ 2

theorem main : H1 → H2 → OMA.R_OeisA7918_conjecture2_R1_H2_R1.H1 := by
  intro h1 h2 p hp h11 hlt h3000
  by_cases h : p = 11
  · exact h1 p hp h11 hlt h3000 h
  · exact h2 p hp h11 hlt h3000 h

end OMA.R_OeisA7918_conjecture2_R1_H2_R1_H1_R1
