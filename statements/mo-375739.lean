import Mathlib

/-!
# Why 1/12 arises in this summatory function?

Source: https://mathoverflow.net/questions/375739/why-frac112-arises-in-this-summatory-function
Author's plotting code: https://pastebin.com/raw/NL237jHc
Credit: @kent234535

This formalizes the third question, about the fit to the difference of the two
shifted prefix sums. It gives the logarithmic coefficient and the entire
leading periodic profile, whose first Fourier mode accounts for the sine fit.
The sum follows the plotting code: both the divisor sum and the approximation
are evaluated at each summation index. This statement addresses the third
question; the sign-change question is separate.
-/

namespace OMA.S_mo_375739

open scoped BigOperators
open Finset

noncomputable def truncatedHarmonic (x : ℝ) : ℝ :=
  Real.log x + Real.eulerMascheroniConstant + 1 / (2 * x) -
    1 / (12 * x ^ 2) + 1 / (120 * x ^ 4)

noncomputable def approximation (n : ℕ) (x : ℝ) : ℝ :=
  (2 * (n : ℝ) + 1) * truncatedHarmonic x - x ^ 2 - x

noncomputable def shiftedRoot (n : ℕ) : ℝ :=
  let t := Real.sqrt n
  t - (t - 1) / (2 * t)

def divisorSummatory (n : ℕ) : ℕ :=
  ∑ j ∈ range n, n / (j + 1)

noncomputable def correctionOne (n : ℕ) : ℝ :=
  approximation n (shiftedRoot n) - 1 / 12

noncomputable def correctionTwo (n : ℕ) : ℝ :=
  approximation n (Nat.sqrt n) + 1 / 12

noncomputable def errorSum (correction : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range n, ((divisorSummatory (j + 1) : ℝ) - correction (j + 1))

/-- The third Bernoulli polynomial, evaluated at the fractional part of the square root. -/
noncomputable def phase (v : ℝ) : ℝ := v ^ 3 - 3 * v ^ 2 / 2 + v / 2

noncomputable def fitError (n : ℕ) : ℝ :=
  errorSum correctionOne n - errorSum correctionTwo n +
    (4 / 3 : ℝ) * Real.sqrt n * phase (Real.sqrt n - (⌊Real.sqrt n⌋₊ : ℝ)) -
    (107 / 480 : ℝ) * Real.log n

/-- The remainder is bounded, and the leading periodic term has the indicated sine coefficient. -/
theorem main :
    (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |fitError n| ≤ C) ∧
      2 * (∫ x : ℝ in (0 : ℝ)..1, (-(4 / 3 : ℝ) * phase x) * Real.sin (2 * Real.pi * x)) =
        -2 / Real.pi ^ 3 := by
  sorry

end OMA.S_mo_375739
