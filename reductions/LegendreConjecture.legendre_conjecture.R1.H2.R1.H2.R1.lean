import OMAReductions.R_LegendreConjecture_legendre_conjecture_R1_H2_R1
import Mathlib

/-!
# Step `LegendreConjecture…R1.H2.R1.H2.R1`: split off the boundary value `n = 1001`

`H2` of that reduction asserts that for every `n > 1000` there is a shift `d ∈ [1, 2n]` with `n + d` odd and
`n² + d` prime:

    ∀ n, 1000 < n → ∃ d, 1 ≤ d ∧ d ≤ 2n ∧ (n + d) % 2 = 1 ∧ (n² + d).Prime

The hypothesis `1000 < n` makes `1001` the smallest admissible value, so the split is by `n = 1001` versus
`1001 < n`:

* `H1` — `n = 1001`: a **single finite search** over `d ∈ [1, 2002]` with `1001 + d` odd, testing primality of
  `1001² + d = 1002001 + d`. All quantities are concrete and the range is a bounded interval of 2002 candidates.
* `H2` — `1001 < n`: the general case, where the existence must be argued for arbitrary `n` above the threshold.

The branches are exhaustive and decidable. The witness `d` is **bound by `n`** rather than a free constant of the
statement, so no constant-combination arises (round 597's distinction) and the glue is a plain case split.
`n = 1001` is genuinely the boundary of the admissible set — the one case a uniform-in-`n` argument need not cover.
-/

-- Reduction LegendreConjecture.legendre_conjecture.R1.H2.R1.H2.R1 of step
-- LegendreConjecture.legendre_conjecture.R1.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_LegendreConjecture_legendre_conjecture_R1_H2_R1_H2_R1

/-- The boundary value `n = 1001`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → n = 1001 →
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ 2 * n ∧ (n + d) % 2 = 1 ∧ (n ^ 2 + d).Prime

/-- The general case `1001 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≠ 1001 →
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ 2 * n ∧ (n + d) % 2 = 1 ∧ (n ^ 2 + d).Prime

theorem main : H1 → H2 → OMA.R_LegendreConjecture_legendre_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 1001
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_LegendreConjecture_legendre_conjecture_R1_H2_R1_H2_R1
