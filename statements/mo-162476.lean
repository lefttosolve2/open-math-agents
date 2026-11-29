import Mathlib

/-!
# MO 162476: number cubes with consecutive line sums

Source: https://mathoverflow.net/questions/162476
Credit: @antonumias24-tech

The question. Place integers in an `n × n × n` array so that all `3n²` line sums (sums along the
axis-parallel lines) are consecutive integers. The asker has ad hoc solutions for `n = 2, 3, 5, 7`
and a product construction, and asks for a construction general enough to work, say, for all
primes.

Translation choices.
* An array is `A : Fin n → Fin n → Fin n → ℤ`. A line is given by an axis `d : Fin 3` and the two
  fixed coordinates `(u, v)` (in increasing axis order of the two other axes); `lineSum A (d, u, v)`
  is the sum along it.
* "The `3n²` line sums are consecutive integers" is: `lineSum A` is injective and its range is
  `{s, s + 1, …, s + 3n² - 1}` for some integer `s`.
* `main` states the positive answer for all primes: for every prime `p` such a `p × p × p` array
  exists.
-/

namespace OMA.S_mo_162476

/-- The sum of `A` along the line in direction `d` through the fixed coordinates `u, v`. -/
def lineSum {n : ℕ} (A : Fin n → Fin n → Fin n → ℤ) : Fin 3 × Fin n × Fin n → ℤ
  | (d, u, v) => ∑ t : Fin n, if d = 0 then A t u v else if d = 1 then A u t v else A u v t

/-- The `3n²` line sums of `A` are consecutive integers. -/
def HasConsecutiveLineSums {n : ℕ} (A : Fin n → Fin n → Fin n → ℤ) : Prop :=
  Function.Injective (lineSum A) ∧ ∃ s : ℤ, Set.range (lineSum A) = Set.Ico s (s + 3 * n ^ 2)

/-- For every prime `p` there is a `p × p × p` integer array whose line sums are consecutive. -/
theorem main : ∀ p : ℕ, p.Prime → ∃ A : Fin p → Fin p → Fin p → ℤ, HasConsecutiveLineSums A := by
  sorry

end OMA.S_mo_162476
