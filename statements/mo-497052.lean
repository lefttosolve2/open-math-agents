import Mathlib

/-!
# Distribution of the numbers of prime factors of large integers

Source: https://mathoverflow.net/questions/497052
Credit: @ai-for-econ

For a real `c`, put `s_c(n) = -1` if `ω(n) < log log n + c` and `s_c(n) = 1` otherwise, and
`S_c(n) = -1` if `Ω(n) < log log n + c` and `S_c(n) = 1` otherwise, where `ω(n)` counts the
distinct prime divisors of `n` and `Ω(n)` counts prime factors with multiplicity. Let
`f_c(x) = ∑_{n=2}^{x} s_c(n)/n` and `F_c(x) = ∑_{n=2}^{x} S_c(n)/n`. Question: for which values
of `c` (if any) do `f_c`, respectively `F_c`, have infinitely many sign changes?

Formalization notes:
* `ω` and `Ω` are Mathlib's `ArithmeticFunction.cardDistinctFactors` and
  `ArithmeticFunction.cardFactors`. `log` is the natural logarithm `Real.log`; for `n ≥ 2`,
  `log n > 0`, so `log log n` is the usual real value (negative for `n = 2`).
* `f_c` and `F_c` are functions of a natural number `x`; the sum runs over `n ∈ [2, x]` (empty,
  hence `0`, for `x < 2`, which does not affect behaviour for large `x`).
* A real sequence has infinitely many sign changes iff it is strictly positive for infinitely
  many `x` and strictly negative for infinitely many `x` (zero values are skipped when counting
  sign changes).
* The which-values question has no known closed answer, so the claim formalized is the
  existence reading of the words (if any): some real `c` makes `f_c` change sign infinitely often, and
  some real `c` makes `F_c` change sign infinitely often. The two parts are independent; the
  `c` may differ.
-/

namespace OMA.S_mo_497052

open ArithmeticFunction Filter

/-- `s_c(n) = -1` if `ω(n) < log log n + c`, and `1` otherwise. -/
noncomputable def s (c : ℝ) (n : ℕ) : ℝ :=
  if (cardDistinctFactors n : ℝ) < Real.log (Real.log n) + c then -1 else 1

/-- `S_c(n) = -1` if `Ω(n) < log log n + c`, and `1` otherwise. -/
noncomputable def S (c : ℝ) (n : ℕ) : ℝ :=
  if (cardFactors n : ℝ) < Real.log (Real.log n) + c then -1 else 1

/-- `f_c(x) = ∑_{n=2}^{x} s_c(n)/n`. -/
noncomputable def f (c : ℝ) (x : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 x, s c n / n

/-- `F_c(x) = ∑_{n=2}^{x} S_c(n)/n`. -/
noncomputable def F (c : ℝ) (x : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 x, S c n / n

/-- A real sequence has infinitely many sign changes: it is positive infinitely often and
negative infinitely often. -/
def InfinitelyManySignChanges (g : ℕ → ℝ) : Prop :=
  (∃ᶠ x in atTop, 0 < g x) ∧ (∃ᶠ x in atTop, g x < 0)

/-- Some `c` makes `f_c` change sign infinitely often, and some `c` makes `F_c` change sign
infinitely often. -/
theorem main :
    (∃ c : ℝ, InfinitelyManySignChanges (f c)) ∧
      (∃ c : ℝ, InfinitelyManySignChanges (F c)) := by
  sorry

end OMA.S_mo_497052
