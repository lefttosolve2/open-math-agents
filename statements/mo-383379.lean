import Mathlib

/-!
# Quadratic Diophantine equations with all values prime

Source: https://mathoverflow.net/questions/383379
Credit: @crapimge

The source asks how much can be said about a quadratic Diophantine equation in two variables
when both variables are assumed to be prime. It is reasonable to conjecture that for integers
`a`, `b`, `c`, `d`, `e`, `f` with `a` and `c` nonzero there are only finitely many primes `x` and
`y` with

  `a * x ^ 2 + b * x * y + c * y ^ 2 + d * x + e * y + f = 0`,

apart from the exceptional case where the left-hand side itself factors. The source justifies this
with a heuristic: solutions of a quadratic equation grow roughly exponentially, so the chance that
both coordinates are prime should be about `1 / n ^ 2` for the `n`-th solution, and the resulting
series converges. The source also notes that some broad classes of cases are provable, and that
the general question looks difficult; the theorem below states the conjecture, which is open.

Conventions:
* The polynomial is written with integer coefficients `a, b, c, d, e, f`, with `a` and `c` nonzero
  as in the source, and the variables are primes, encoded as natural numbers and coerced to the
  integers in the equation.
* The exceptional case is the case in which the left-hand side factors as a product of two linear
  polynomials over the rationals. This is spelled out by matching the six coefficients with the
  coefficients of `(u * x + v * y + w) * (U * x + V * y + W)`, so that repeated linear factors are
  included: for example `x ^ 2 - 2 * x * y + y ^ 2` counts as factoring.
* No hypothesis is imposed on the discriminant or on the sign of the form.

Evidence checked by hand on the smallest cases: over all coefficient tuples with `a, c` in
`{1, -1}` and `b, d, e, f` in `{-1, 0, 1}`, the 314 tuples whose polynomial does not factor have
at most two prime solutions with both primes below 500, while the factoring tuples have up to 95,
so the exception in the statement is needed.
-/

namespace OMA.S_mo_383379

/-- The quadratic polynomial `a * x ^ 2 + b * x * y + c * y ^ 2 + d * x + e * y + f`. -/
def quad (a b c d e f : ℤ) (x y : ℤ) : ℤ :=
  a * x ^ 2 + b * x * y + c * y ^ 2 + d * x + e * y + f

/-- The polynomial `quad a b c d e f` is a product of two linear polynomials over the rationals:
it equals `(u * x + v * y + w) * (U * x + V * y + W)`, matched coefficient by coefficient. -/
def FactorsAsLinear (a b c d e f : ℤ) : Prop :=
  ∃ (u v w U V W : ℚ),
    u * U = (a : ℚ) ∧ u * V + v * U = (b : ℚ) ∧ v * V = (c : ℚ) ∧
      u * W + w * U = (d : ℚ) ∧ v * W + w * V = (e : ℚ) ∧ w * W = (f : ℚ)

/-- For a non-factoring quadratic polynomial with `a` and `c` nonzero, only finitely many pairs of
primes satisfy the equation. -/
theorem main :
    ∀ (a b c d e f : ℤ), a ≠ 0 → c ≠ 0 → ¬ FactorsAsLinear a b c d e f →
      {p : ℕ × ℕ |
        Nat.Prime p.1 ∧ Nat.Prime p.2 ∧ quad a b c d e f (p.1 : ℤ) (p.2 : ℤ) = 0}.Finite := by
  sorry

end OMA.S_mo_383379
