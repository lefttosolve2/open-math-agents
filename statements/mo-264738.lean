import Mathlib

/-!
# MathOverflow 264738: can `A x + b + C x^{∘-1} = 0` be solved analytically?

URL: https://mathoverflow.net/questions/264738

Question (in our words): for an unknown real vector `x`, real `n × n` matrices `A`, `C` with `C`
diagonal, and a real vector `b`, consider `A x + b + C x^{∘-1} = 0`, where `x^{∘-1}` is the
entrywise inverse of `x`. Is there a way to solve this equation analytically (in closed form),
by completing the square or any other method? The asker allows assuming that `A` and `C` have
nonnegative entries and are invertible.

Encoding choices.
* The diagonal matrix `C` is given by its diagonal `c`, and `x^{∘-1}` is written `c i / x i`;
  a solution must have all `x i ≠ 0`. Row `i` of the equation reads
  `∑ j, A i j * x j + b i + c i / x i = 0`.
* The data are taken rational, and the asker's optional assumptions are imposed: `A` has
  nonnegative entries and nonzero determinant, and `C` has positive diagonal entries. Both
  restrictions only weaken the claim below.
* Solving in closed form is read as expressing a solution by radicals over the data, that is,
  every coordinate of the solution lies in `solvableByRad ℚ ℂ`, the numbers obtained from
  rationals by field operations and `k`-th roots.
* `main` claims: whenever a real solution exists, some real solution can be written in this way.

Status on MathOverflow: unanswered when checked; settled here negatively. For `n = 3`,
`A = [[2, 44, 113], [1, 0, 0], [2, 3, 0]]`, `b = (-7, -1, 1)` and `C = diag(113, 1, 1)`,
eliminating `x 2` and `x 3` shows that `x 1 - 1` is a root of `y^5 - 81 y + 33` for every
solution; this quintic has three real roots (so real solutions exist) and Galois group `S_5`,
so no solution coordinate `x 1` is expressible by radicals.

Credit: @mjkang-estrella
-/

namespace OMA.S_mo_264738

/-- Whenever `A x + b + C x^{∘-1} = 0` has a real solution, it has one whose coordinates are
all expressible by radicals over `ℚ`. -/
theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) (b c : Fin n → ℚ),
    (∀ i j, 0 ≤ A i j) → (∀ i, 0 < c i) → A.det ≠ 0 →
    (∃ x : Fin n → ℝ, (∀ i, x i ≠ 0) ∧
      ∀ i, ∑ j, (A i j : ℝ) * x j + (b i : ℝ) + (c i : ℝ) / x i = 0) →
    ∃ x : Fin n → ℝ, (∀ i, x i ≠ 0) ∧
      (∀ i, ∑ j, (A i j : ℝ) * x j + (b i : ℝ) + (c i : ℝ) / x i = 0) ∧
      ∀ i, ((x i : ℝ) : ℂ) ∈ solvableByRad ℚ ℂ := by sorry

end OMA.S_mo_264738
