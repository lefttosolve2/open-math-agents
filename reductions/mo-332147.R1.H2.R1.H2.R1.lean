import OMAReductions.R_mo_332147_R1_H2_R1
import Mathlib

/-!
# Step `mo-332147.R1.H2.R1.H2.R1`: split off the boundary value `n = 6`

`H2` of that reduction asserts, for every `n > 5` with `2n` not a perfect square, the existence of a prime in
`(n, 2n)` at which the Jacobi symbol of `2n` equals `1`:

    ∀ n, 5 < n → ¬ IsSquare (2*n) → ∃ p, p.Prime ∧ n < p ∧ p < 2n ∧ jacobiSym (2*n) p = 1

The hypothesis `5 < n` makes `6` the smallest admissible value, so the split is by `n = 6` versus `6 < n`:

* `H1` — `n = 6`: here `2n = 12` is not a square, so the side condition is satisfied, and the prime must lie in
  `(6, 12)` with a fixed Jacobi condition. This is a **single finite search** over a few candidates.
* `H2` — `6 < n`: the general case. Note this branch must still carry the hypothesis `¬ IsSquare (2n)`, which is
  *not* automatic as `n` grows (it fails whenever `2n` is an even square, e.g. `n = 8`); the branch is therefore
  restricted to the `n` for which `2n` is squarefree up to its odd part, and the existence argument runs under that
  restriction.

The branches are exhaustive and decidable, and they are disjoint in substance: the boundary case has a concrete
`2n`, while the general case must respect the square-freeness side condition for every `n`. `main` supplies the
case by `by_cases`.
-/

-- Reduction mo-332147.R1.H2.R1.H2.R1 of step mo-332147.R1.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_mo_332147_R1_H2_R1_H2_R1

/-- The boundary value `n = 6`. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → ¬ IsSquare (2 * n) → n = 6 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ jacobiSym (2 * (n : ℤ)) p = 1

/-- The general case `6 < n`, still under the square-freeness side condition. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 < n → ¬ IsSquare (2 * n) → n ≠ 6 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ jacobiSym (2 * (n : ℤ)) p = 1

theorem main : H1 → H2 → OMA.R_mo_332147_R1_H2_R1.H2 := by
  intro h1 h2 n hn hnsq
  by_cases h : n = 6
  · exact h1 n hn hnsq h
  · exact h2 n hn hnsq h

end OMA.R_mo_332147_R1_H2_R1_H2_R1
