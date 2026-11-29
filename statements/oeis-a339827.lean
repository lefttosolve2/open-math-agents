import Mathlib

/-!
# OEIS A339827: first occurrence of initial blocks of one bisection of the Fibonacci word in the other

Source: https://oeis.org/A339827
Credit: @lightsmite

Let `W` be the infinite Fibonacci word A003849 (`0, 1, 0, 0, 1, 0, 1, 0, 0, 1, …`), let A339824 be
its even bisection `W(0), W(2), W(4), …` and A339825 its odd bisection `W(1), W(3), W(5), …`
(both offset 0). A339827(n) (offset 1) is the least `k` such that a first `n`-block occurs in the
other bisection beginning at the `k`-th term (terms counted from 1).

Conjecture (Clark Kimberling, Dec 2020, in the entry): "the sequence includes infinitely many
distinct numbers". We state this conjecture; the further remark that it would imply every finite
block occurs infinitely often in the other bisection is not stated.

Formalization notes.
* Which block is searched in which word. The entry's name says "the first `n`-block in A339824
  occurs in A339825", but its data (all 67 listed terms `3, 4, 4, 8, 8, …, 46`) are exactly the
  least positions `k ≥ 1` at which the first `n` terms of A339825 (the odd bisection) occur in
  A339824 (the even bisection); the name's reading gives instead the data of the companion entry
  A339826 (`2, 2, 3, 7, …`), whose name is swapped the same way. The entry's own example
  ("block #1 of A339825 is 1, which first occurs in A339824 beginning at the 3rd term, so
  a(1) = 3") also follows the data. We use the reading that matches the data: the first `n` terms of
  A339825 are searched for in A339824. Checked in Python: this reproduces all 67 listed terms.
* `W` is given by the entry's Mathematica formula `W(n) = 2 - ⌊(n+2)φ⌋ + ⌊(n+1)φ⌋` with
  `φ = Real.goldenRatio` (checked in Python to agree with the morphism `0 ↦ 01, 1 ↦ 0` fixed point
  for the first 60000 letters).
* The `k`-th term (from 1) of A339824 is `u (k - 1)`; `a n` is the infimum of the admissible
  `k ≥ 1` (the junk value `0` occurs only if there is none, and then for all larger `n` too, so it
  cannot create infinitely many values). Distinct values are counted over `n ≥ 1`, the entry's
  offset.
-/

namespace OMA.S_oeis_a339827

/-- A003849(n): the infinite Fibonacci word, `2 - ⌊(n+2)φ⌋ + ⌊(n+1)φ⌋` (offset 0). -/
noncomputable def W (n : ℕ) : ℤ :=
  2 - ⌊((n + 2 : ℕ) : ℝ) * Real.goldenRatio⌋ + ⌊((n + 1 : ℕ) : ℝ) * Real.goldenRatio⌋

/-- A339824(n): even bisection of the Fibonacci word, `W(2n)`. -/
noncomputable def u (n : ℕ) : ℤ := W (2 * n)

/-- A339825(n): odd bisection of the Fibonacci word, `W(2n+1)`. -/
noncomputable def v (n : ℕ) : ℤ := W (2 * n + 1)

/-- A339827(n), as given by its data: the least `k ≥ 1` such that the first `n` terms of A339825
occur in A339824 starting at its `k`-th term. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ ∀ i < n, v i = u (k - 1 + i)}

/-- A339827: the sequence includes infinitely many distinct numbers. -/
theorem main : Set.Infinite (a '' Set.Ici 1) := by
  sorry

end OMA.S_oeis_a339827
