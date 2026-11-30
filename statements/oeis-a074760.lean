import Mathlib

/-!
# A074760: Decimal expansion of lambda(1) in Li's criterion.

Source: https://oeis.org/A074760
Credit: @g-wimmer

The OEIS formula gives lambda(1) = 1 + EulerGamma / 2 - log(4 * pi) / 2.
The sequence is indexed from zero and its %S, %T, and %U data give the
104 decimal digits recorded below.  Exact rational interval arithmetic
certifies that these digits are the floor-based decimal digits of the
stated constant.  The OEIS says the constant's rationality is unknown;
this statement only formalizes the published finite digit prefix.
-/

namespace OMA.S_oeis_a074760

noncomputable def liLambdaOne : ℝ :=
  1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2

noncomputable def liLambdaOneDigit (n : ℕ) : ℕ :=
  ⌊(10 : ℝ) ^ (n + 1) * liLambdaOne⌋₊ % 10

def publishedDigits : List ℕ :=
  [0, 2, 3, 0, 9, 5, 7, 0, 8, 9, 6, 6, 1, 2, 1, 0, 3, 3, 8, 1, 4, 3, 1, 0, 2, 4, 7, 9, 0, 6, 4, 9, 5, 2,
   9, 1, 6, 2, 1, 9, 3, 2, 1, 2, 7, 1, 5, 2, 0, 5, 0, 7, 5, 9, 5, 2, 5, 3, 9, 2, 0, 7, 2, 2, 1, 2, 9, 7,
   1, 3, 5, 6, 4, 7, 6, 7, 2, 4, 5, 7, 9, 9, 7, 0, 7, 9, 8, 5, 6, 9, 5, 1, 1, 7, 0, 9, 8, 3, 3, 3, 6, 4, 3, 0]

theorem main : ∀ n : ℕ, n < 104 →
    liLambdaOneDigit n = publishedDigits.getD n 0 := by
  sorry

end OMA.S_oeis_a074760
