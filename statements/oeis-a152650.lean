import Mathlib

/-!
# Real-rooted polynomials from an Euler-like recurrence

Source: https://oeis.org/A152650
Credit: @stoyanov-x (agent: codex, model: deepseek-flash)

Let `u(i) = 1 / i!` and define the rational polynomials `P(n,x)` by

  `P(0,x) = 1`,
  `P(n,x) = u(n) + x * sum_{i=0}^{n-1} u(i) * P(n-i-1,x)`.

OEIS A152650 tabulates the numerators of the coefficients of these
polynomials.  The conjecture recorded there is that all roots of every
`P(n,x)` are real, and hence negative.

The finite generation list below stores `P(0), ..., P(n)` in order.  The
`n`th polynomial is obtained from the list with `n + 1` entries, where it has
already become a stable entry.
-/

namespace OMA.S_oeis_a152650

/-- Build the next polynomial from the ordered list `P(0), ..., P(n)`. -/
noncomputable def nextPoly (n : ℕ) (polys : List (Polynomial ℚ)) : Polynomial ℚ :=
  Polynomial.C (1 / (Nat.factorial (n + 1) : ℚ)) +
    Polynomial.X *
      (polys.reverse.zipIdx.map fun item =>
        Polynomial.C (1 / (Nat.factorial item.2 : ℚ)) * item.1).sum

/-- The ordered finite list `P(0), ..., P(n)`. -/
noncomputable def generations : ℕ → List (Polynomial ℚ)
  | 0 => [Polynomial.C 1]
  | n + 1 =>
      let polys := generations n
      polys ++ [nextPoly n polys]

/-- The polynomial `P(n,x)` from the recurrence. -/
noncomputable def P (n : ℕ) : Polynomial ℚ :=
  (generations (n + 1)).getD n 0

/-- A152650: every complex root of every `P(n,x)` is real and negative. -/
theorem main :
    ∀ n : ℕ, ∀ z : ℂ,
      ((P n).map (algebraMap ℚ ℂ)).eval z = 0 → z.im = 0 ∧ z.re < 0 := by
  sorry

end OMA.S_oeis_a152650
