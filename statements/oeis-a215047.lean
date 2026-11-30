import Mathlib

/-!
# A215047: number of primes of the form 1 + b^2 for 1 < b < 10^n

Source: https://oeis.org/A215047
Credit: @synrize

A215047 (Henryk Dabrowski, 2012) is defined as: the number of primes of the form `1 + b^2`
with `1 < b < 10^n`.  Its data line starts

  3, 18, 111, 840, 6655, 54109, 456361, 3954180, 34900212, 312357933, ...

and the entry records the conjecture

  It is conjectured that a(n) is asymptotic to 0.6864067 li(10^n).

Reading of the source (conventions made explicit):
* `b` is a natural number with `1 < b < 10^n`, i.e. `2 <= b <= 10^n - 1`, such that `1 + b^2` is
  prime; the offset of the entry is 1.
* `li` is the logarithmic integral.  Here it is defined as `li x = ∫ t in 2..x, 1 / log t`.  The
  principal-value logarithmic integral `∫ t in 0..x, 1 / log t` differs from this one by the
  constant `li 2 = 1.0451637...`, which is irrelevant to an asymptotic relation.
* `0.6864067` is a 7-digit truncation of the Hardy-Littlewood constant of the polynomial
  `X^2 + 1`, divided by 2.  The exact constant is

    `C / 2`, where `C = ∏ p, (1 - omega p / p) / (1 - 1 / p)`

  is the Euler product over the primes `p`, and `omega p` is the number of roots of `X^2 + 1`
  modulo `p`: `omega p = 2` for `p = 1 mod 4`, `omega p = 0` for `p = 3 mod 4` and `omega 2 = 1`.
  The product converges (conditionally, over the primes in increasing order) to
  `C = 1.37281346...`, hence `C / 2 = 0.68640673...`.  The exact constant `C / 2` is the one
  formalised in `main`: as an asymptotic equivalence, the claim is correct with the exact
  constant, while the printed decimal is only its truncation.
* The asymptotic is a `Filter.Tendsto` statement at infinity.

Data check: with `a` as defined below, evaluation gives `a 1 = 3` and `a 2 = 18` (for `n = 1` the
only primes `1 + b^2` with `2 <= b <= 9` are `5, 17, 37`); the same definition gives `a 3 = 111`
and `a 4 = 840`, matching the first four terms of the data line.
-/

namespace OMA.S_oeis_a215047

/-- A215047(n): the number of primes of the form `1 + b^2` with `1 < b < 10^n`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 2 (10 ^ n - 1)).filter (fun b : ℕ => Nat.Prime (b ^ 2 + 1))).card

/-- The number of roots of `X^2 + 1` modulo the prime `p`. -/
def omega (p : ℕ) : ℕ :=
  if p = 2 then 1 else if p % 4 = 1 then 2 else 0

/-- The local factor at `p` of the Hardy-Littlewood Euler product for `X^2 + 1`. -/
noncomputable def localFactor (p : ℕ) : ℝ :=
  if p.Prime then (1 - (omega p : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) else 1

/-- The Euler product of the local factors over the primes below `N`. -/
noncomputable def partialProduct (N : ℕ) : ℝ :=
  ((Finset.range N).filter Nat.Prime).prod localFactor

/-- The Hardy-Littlewood constant `C` for the polynomial `X^2 + 1`, as the limit of the partial
Euler products along the primes in increasing order. -/
noncomputable def C : ℝ := Filter.limUnder Filter.atTop partialProduct

/-- The logarithmic integral `li x = ∫ t in 2..x, 1 / log t`. -/
noncomputable def li (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t

/-- The conjecture of A215047: the number of primes of the form `1 + b^2` with `1 < b < 10^n` is
asymptotic to `(C / 2) * li(10^n)`, i.e. to `0.6864067... * li(10^n)` as printed in the entry. -/
theorem main :
    Filter.Tendsto
      (fun n : ℕ => (a n : ℝ) / ((C / 2) * li ((10 : ℝ) ^ n)))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a215047
