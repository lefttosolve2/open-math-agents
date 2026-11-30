import Mathlib

/-!
# A215048: number of primes of the form 1 + b^4 for 1 < b < 10^n

Source: https://oeis.org/A215048
Credit: @synrize

A215048 (Henryk Dabrowski, 2012) is defined as: the number of primes of the form `1 + b^4`
with `1 < b < 10^n`.  Its data line starts

  3, 17, 110, 789, 6395, 52610, 445868, 3857543, 34057327, ...

and the entry records the conjecture

  It is conjectured that a(n) is asymptotic to 0.66974*li(10^n).

Reading of the source (conventions made explicit):
* `b` is a natural number with `1 < b < 10^n`, i.e. `2 <= b <= 10^n - 1`, such that `1 + b^4` is
  prime; the offset of the entry is 1.
* `li` is the logarithmic integral.  Here it is defined as `li x = ∫ t in 2..x, 1 / log t`.  The
  principal-value logarithmic integral `∫ t in 0..x, 1 / log t` differs from this one by the
  constant `li 2 = 1.0451637...`, which is irrelevant to an asymptotic relation.
* `0.66974` is a truncation of the Hardy-Littlewood constant of the polynomial `X^4 + 1`, divided
  by 4.  The exact constant is

    `C / 4`, where `C = ∏ p, (1 - omega p / p) / (1 - 1 / p)`

  is the Euler product over the primes `p`, and `omega p` is the number of roots of `X^4 + 1`
  modulo `p`: `omega p = 4` for `p = 1 mod 8`, `omega p = 0` for the odd primes with
  `p = 3, 5, 7 mod 8` and `omega 2 = 1` (since `X^4 + 1` has the single root `1` modulo `2`).
  The product converges (conditionally, over the primes in increasing order), and the exact
  constant `C / 4` is the one formalised in `main`: as an asymptotic equivalence, the claim is
  correct with the exact constant, while the printed decimal is only its truncation.
* The asymptotic is a `Filter.Tendsto` statement at infinity.

Data check: with `a` as defined below, evaluation gives `a 1 = 3` and `a 2 = 17`, and further
`a 3 = 110`, `a 4 = 789`, `a 5 = 6395`, matching the first five terms of the data line (for
`n = 1` the primes `1 + b^4` with `2 <= b <= 9` are `17, 257, 1297`).
-/

namespace OMA.S_oeis_a215048

/-- A215048(n): the number of primes of the form `1 + b^4` with `1 < b < 10^n`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 2 (10 ^ n - 1)).filter (fun b : ℕ => Nat.Prime (b ^ 4 + 1))).card

/-- The number of roots of `X^4 + 1` modulo the prime `p`. -/
def omega (p : ℕ) : ℕ :=
  if p = 2 then 1 else if p % 8 = 1 then 4 else 0

/-- The local factor at `p` of the Hardy-Littlewood Euler product for `X^4 + 1`. -/
noncomputable def localFactor (p : ℕ) : ℝ :=
  if p.Prime then (1 - (omega p : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) else 1

/-- The Euler product of the local factors over the primes below `N`. -/
noncomputable def partialProduct (N : ℕ) : ℝ :=
  ((Finset.range N).filter Nat.Prime).prod localFactor

/-- The Hardy-Littlewood constant `C` for the polynomial `X^4 + 1`, as the limit of the partial
Euler products along the primes in increasing order. -/
noncomputable def C : ℝ := Filter.limUnder Filter.atTop partialProduct

/-- The logarithmic integral `li x = ∫ t in 2..x, 1 / log t`. -/
noncomputable def li (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t

/-- The conjecture of A215048: the number of primes of the form `1 + b^4` with `1 < b < 10^n` is
asymptotic to `(C / 4) * li(10^n)`, i.e. to `0.66974... * li(10^n)` as printed in the entry. -/
theorem main :
    Filter.Tendsto
      (fun n : ℕ => (a n : ℝ) / ((C / 4) * li ((10 : ℝ) ^ n)))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a215048
