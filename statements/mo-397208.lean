import Mathlib

/-!
# A recursion involving binomial coefficients

Let `a n = (1 / (2n+1)) * binomial(3n, n)`. The question states as known (it points to the OEIS)
that `a n = sum over i, j, k >= 0 with i + j + k = n - 1 of a i * a j * a k`.

This formalizes that stated classical recursion for the finite range `1 <= n <= 12` (the
numbers `a n` are taken in the rationals, the triple sum is written as an iterated sum over
`i < n` and `j < n - i` with `k = n - 1 - i - j`). The q-analogue asked for in the question and
the general `n` are not formalized.

Source: https://mathoverflow.net/questions/397208

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_397208

/-- `a n = binomial(3n, n) / (2n + 1)` as a rational number. -/
def a (n : ℕ) : ℚ := (Nat.choose (3 * n) n : ℚ) / (2 * n + 1)

theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 12 →
    a n = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (n - i), a i * a j * a (n - 1 - i - j) := by
  sorry

end OMA.S_mo_397208
