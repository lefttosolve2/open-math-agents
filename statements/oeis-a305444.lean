import Mathlib

/-!
# A305444: a(n) = product of `p - 2` over the odd prime divisors `p` of `n`

Source: https://oeis.org/A305444
Credit: @synrize

A305444 (Markus Sigg, 2018) is defined by

  a(n) = Product_{p is odd and prime and divisor of n} (p - 2),

with `a(1) = 1` (empty product).  Its data line starts

  1, 1, 1, 1, 3, 1, 5, 1, 1, 3, 9, 1, 11, 5, 3, 1, 15, 1, 17, 3, 5, 9, 21, 1, ...

The entry records the asymptotic formula (Amiram Eldar, 2022)

  Sum_{k=1..n} a(k) ~ c * n^2, where c = (2/3) * Product_{p prime} (1 - 3/(p*(p+1)))
                                   = 0.1950799046... .

Reading of the source (conventions made explicit):
* The sum runs over `k = 1, ..., n`, as printed; `a` is multiplicative with `a(1) = 1`.
* The constant `c` is the exact Euler product `(2/3) * prod_p (1 - 3/(p*(p+1)))`, not the printed
  decimal: the decimal is only a truncation of the constant.  The product converges absolutely, so
  it is defined in the file as `(2/3)` times the limit of the partial products over the primes in
  increasing order.
* The asymptotic is a `Filter.Tendsto` statement at infinity: the ratio of the partial sum to
  `c * n^2` tends to `1`.

Data check: evaluating the definition below gives the data line
`1, 1, 1, 1, 3, 1, 5, 1, 1, 3, 9, 1, 11, 5, 3, 1` for `n = 1, ..., 16`, and the partial sums satisfy
`(sum_{k=1..n} a(k)) / n^2 = 0.1952172` for `n = 10^4` and `= 0.195079886` for `n = 10^6`, matching
the printed value `c = 0.1950799046...` of the constant.
-/

namespace OMA.S_oeis_a305444

/-- A305444(n): the product of `p - 2` over the odd primes `p` dividing `n` (empty product `1`). -/
def a (n : ℕ) : ℕ :=
  (n.divisors.filter (fun p => p.Prime ∧ p ≠ 2)).prod (fun p => p - 2)

/-- The local factor at `p` of the Euler product `prod_p (1 - 3/(p*(p+1)))`. -/
noncomputable def localFactor (p : ℕ) : ℝ :=
  if p.Prime then 1 - 3 / ((p : ℝ) * ((p : ℝ) + 1)) else 1

/-- The partial Euler product over the primes below `N`. -/
noncomputable def partialProduct (N : ℕ) : ℝ :=
  ((Finset.range N).filter Nat.Prime).prod localFactor

/-- The constant `c = (2/3) * prod_p (1 - 3/(p*(p+1)))` of the asymptotic formula, as the limit of
the partial Euler products along the primes in increasing order. -/
noncomputable def C : ℝ :=
  (2 / 3) * Filter.limUnder Filter.atTop partialProduct

/-- The asymptotic formula recorded in A305444: the partial sums of `a` up to `n` are asymptotic to
`c * n^2` with the exact constant `c` defined above. -/
theorem main :
    Filter.Tendsto
      (fun n : ℕ => ((Finset.Icc 1 n).sum (fun k => (a k : ℝ)) / (C * (n : ℝ) ^ 2)))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a305444
