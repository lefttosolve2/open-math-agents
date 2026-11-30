import Mathlib

/-!
# A327597: a(n) = numerator((a(n-1) + a(n-2) + 1)/a(n-1)), a(1) = 1, a(2) = 2

Source: https://oeis.org/A327597
Credit: @synrize

The OEIS entry (Vimal Vinod, 2019) defines `a(1) = 1`, `a(2) = 2` and, for `n >= 3`,
`a(n) = numerator((a(n-1) + a(n-2) + 1) / a(n-1))`, the numerator being taken after the
fraction is put in lowest terms.  The data line starts `1, 2, 2, 5, 8, 7, 16, 3, 20, 6, 9,
16, 13, 30, ...`; for instance `a(6) = numerator(14/8) = numerator(7/4) = 7`.

The comment formalised here is:

  "As n goes to infinity, 32 < (a(n+1) + a(n))/(a(n+1) - a(n)) < 32.35 (conjectured)."

Reading of the source: "as n goes to infinity" is read in the standard sense of an eventual
statement, i.e. there is `N` such that the displayed double inequality holds for every
`n >= N`; `32.35` is the decimal of the source, written as `3235/100`.  (The entry also
conjectures a bound for the *average* reduction, `0.621 < a(n)/(a(n-1)+a(n-2)+1) < 0.622`;
that one is a statement about the running average of the individual reductions and is not
formalised here, because the average itself is not defined exactly in the entry.)

Conventions: the sequence is indexed from 1 (OEIS offset 1); `a 0 = 1` is a placeholder
outside the offset.  Numerators are taken from the rational value, so the reduction to
lowest terms in the source's `numerator` is the reduction performed by `ℚ`.
-/

namespace OMA.S_oeis_a327597

/-- A327597(n) for `n >= 1` (`a 0 = 1` is a placeholder outside the offset). -/
noncomputable def a : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | n + 3 =>
    (((a (n + 2) : ℚ) + (a (n + 1) : ℚ) + 1) / (a (n + 2) : ℚ)).num.natAbs

/-- The conjecture of the entry: eventually `32 < (a(n+1)+a(n))/(a(n+1)-a(n)) < 32.35`. -/
theorem main : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (32 : ℝ) < ((a (n + 1) : ℝ) + (a n : ℝ)) / ((a (n + 1) : ℝ) - (a n : ℝ)) ∧
      ((a (n + 1) : ℝ) + (a n : ℝ)) / ((a (n + 1) : ℝ) - (a n : ℝ)) < ((3235 : ℝ) / 100) := by
  sorry

end OMA.S_oeis_a327597
