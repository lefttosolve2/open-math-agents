import Mathlib

/-!
# A124161: a(n) = n*(n-1)*(n^3 + 21*n^2 - 4*n + 96)/120.

Source: https://oeis.org/A124161
Credit: @jeonbik

The sequence A124161 (N. J. A. Sloane, Dec 2006; keyword easy) is the
sequence with the closed form in the title. Its linear recurrence and
initial values are from the FORMULA section of the source entry
(Colin Barker, Jan 16 2017): a(n) = 6*a(n-1) - 15*a(n-2) +
20*a(n-3) - 15*a(n-4) + 6*a(n-5) - a(n-6) for n > 5, with
a(0) = 0, a(1) = 0, a(2) = 3, a(3) = 15, a(4) = 48, a(5) = 121.
The reference is P. A. MacMahon, Properties of prime numbers deduced
from the calculus of symmetric functions, Proc. London Math. Soc. 23
(1923), 290-316, p. 301; the brief notes the sequence arises in
studying the Goldbach conjecture.

The statement below is the title formula, with a defined by the
recurrence above. The recurrence is stated over the integers because
it has negative coefficients: truncated natural subtraction would be
wrong. The numerator n*(n-1)*(n^3+21*n^2-4*n+96) is divisible by 120
for every n (checked for all residue classes mod 120), so the integer
division in the statement is exact. The identity was checked
numerically for n = 0, ..., 199 against the recurrence.

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a124161

/-- A124161, defined by its linear recurrence with the initial values
from the FORMULA section of the source entry. Over the integers, since
the recurrence has negative coefficients. -/
def a : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 3
  | 3 => 15
  | 4 => 48
  | 5 => 121
  | n + 6 => 6 * a (n + 5) - 15 * a (n + 4) + 20 * a (n + 3) - 15 * a (n + 2) +
      6 * a (n + 1) - a n

/-- The title formula of OEIS A124161: the closed form of the sequence. -/
theorem main : ∀ n : ℕ,
    a n = ((n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) ^ 3 + 21 * (n : ℤ) ^ 2 - 4 * (n : ℤ) + 96)) / 120 := by
  sorry

end OMA.S_oeis_a124161
