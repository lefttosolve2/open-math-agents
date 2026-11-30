import Mathlib

/-!
# A215058: number of primes of the form 1 + b^128 for 1 < b < 10^n

Source: https://oeis.org/A215058
Credit: @synrize

A215058 (Henryk Dabrowski, 2012) is defined as: the number of primes of the form `1 + b^128`
with `1 < b < 10^n`.  Its data line starts

  0, 0, 7, 25, 242, 1933, 16080, 139921, 1234958

and the entry records the conjecture

  It is conjectured that a(n) is asymptotic to 0.0242888*li(10^n).

Reading of the source (conventions made explicit):
* `b` is a natural number with `1 < b < 10^n`, i.e. `2 <= b <= 10^n - 1`, such that `1 + b^128` is
  prime; the offset of the entry is 1.
* `li` is the logarithmic integral.  Here it is defined as `li x = ∫ t in 2..x, 1 / log t`.  The
  principal-value logarithmic integral `∫ t in 0..x, 1 / log t` differs from this one by the
  constant `li 2 = 1.0451637...`, which is irrelevant to an asymptotic relation.
* `0.0242888` is a truncation of the Hardy-Littlewood constant of the polynomial `X^128 + 1`,
  divided by 128.  The exact constant is

    `C / 128`, where `C = ∏ p, (1 - omega p / p) / (1 - 1 / p)`

  is the Euler product over the primes `p`, and `omega p` is the number of roots of `X^128 + 1`
  modulo `p`: `omega p = 128` when `p = 1 mod 256` and `omega p = 0` for the other odd primes,
  while `omega 2 = 1` (there is the single root `1` modulo `2`).  The product converges
  (conditionally, over the primes in increasing order), and the exact constant `C / 128` is the
  one formalised in `main`: as an asymptotic equivalence, the claim is correct with the exact
  constant, while the printed decimal is only its truncation.
* The asymptotic is a `Filter.Tendsto` statement at infinity.

Data check: with `a` as defined below, evaluating the definition gives `a 1 = 0`, `a 2 = 0`, `a 3 = 7`, matching the first 3 terms of the data line (for `n = 3` they are the seven bases `b = 120, 190, 234, 506, 532, 548, 960`).
For every `n` only even `b` can contribute: an odd `b > 1` makes `b^128 + 1` even and larger than `2`.
-/

namespace OMA.S_oeis_a215058

/-- A215058(n): the number of primes of the form `1 + b^128` with `1 < b < 10^n`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 2 (10 ^ n - 1)).filter (fun b : ℕ => Nat.Prime (b ^ 128 + 1))).card

/-- The number of roots of `X^128 + 1` modulo the prime `p`. -/
def omega (p : ℕ) : ℕ :=
  if p = 2 then 1 else if p % 256 = 1 then 128 else 0

/-- The local factor at `p` of the Hardy-Littlewood Euler product for `X^128 + 1`. -/
noncomputable def localFactor (p : ℕ) : ℝ :=
  if p.Prime then (1 - (omega p : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) else 1

/-- The Euler product of the local factors over the primes below `N`. -/
noncomputable def partialProduct (N : ℕ) : ℝ :=
  ((Finset.range N).filter Nat.Prime).prod localFactor

/-- The Hardy-Littlewood constant `C` for the polynomial `X^128 + 1`, as the limit of the partial
Euler products along the primes in increasing order. -/
noncomputable def C : ℝ := Filter.limUnder Filter.atTop partialProduct

/-- The logarithmic integral `li x = ∫ t in 2..x, 1 / log t`. -/
noncomputable def li (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t

/-- The conjecture of A215058: the number of primes of the form `1 + b^128` with `1 < b < 10^n` is
asymptotic to `(C / 128) * li(10^n)`, i.e. to `0.0242888... * li(10^n)` as printed in the entry. -/
theorem main :
    Filter.Tendsto
      (fun n : ℕ => (a n : ℝ) / ((C / 128) * li ((10 : ℝ) ^ n)))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a215058
