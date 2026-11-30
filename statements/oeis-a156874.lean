import Mathlib

/-!
# A156874: number of Sophie Germain primes up to `n`, and the Hardy-Littlewood conjecture

Source: https://oeis.org/A156874
Credit: @synrize

A156874 is defined as: number of Sophie Germain primes `<= n`, where a Sophie Germain prime is a
prime `p` for which `2 * p + 1` is also prime (A005384: `2, 3, 5, 11, 23, 29, ...`); its data,
with offset 1, begins `0, 1, 2, 2, 3, 3, ...,` and the entry notes
`a(n) = Sum_{k=1..n} [characteristic function of Sophie Germain primes](k)`.

The comment of the entry records the Hardy-Littlewood conjecture:

  Hardy-Littlewood conjecture: a(n) ~ 2*C2*n/(log(n))^2, where C2=0.6601618158... is the twin
  prime constant (see A005597).

A005597 is described as the decimal expansion of the twin prime constant
`C_2 = Product_{ p prime >= 3 } (1 - 1/(p-1)^2)`, which is the definition used below.

Reading of the source (conventions made explicit):
* A Sophie Germain prime is a prime `p` with `2 * p + 1` prime; `2` is included, since
  `2 * 2 + 1 = 5` is prime and the data of A005384 starts with `2`.
* `a n` counts Sophie Germain primes `p` with `1 <= p <= n`, matching the offset 1 of the entry
  (`a 1 = 0`, `a 2 = 1`, `a 3 = 2`, `a 5 = 3`, `a 11 = 4`).
* `C2` is the Euler product over primes `p >= 3` of `1 - 1/(p-1)^2`; the value `0.6601618158...`
  quoted in the entry is its decimal expansion.  It is written as an infinite product `∏'`, the
  standard definition of the constant.
* The asymptotic `a(n) ~ 2*C2*n/(log(n))^2` is read as `Asymptotics.IsEquivalent` of the two
  real functions of `n`, as written in the entry.  The conjecture is about all `n -> infinity`;
  no truncation or restriction of the range is part of the statement.
-/

namespace OMA.S_oeis_a156874

/-- A Sophie Germain prime: a prime `p` such that `2 * p + 1` is also prime. -/
def IsSophieGermainPrime (p : ℕ) : Prop :=
  p.Prime ∧ (2 * p + 1).Prime

/-- The twin prime constant `C_2 = Product_{p prime >= 3} (1 - 1/(p-1)^2)`, as recorded in
A005597 (and used in the A156874 comment); its decimal value is `0.6601618158...`. -/
noncomputable def twinPrimeConstant : ℝ :=
  ∏' p : {p : ℕ // p.Prime ∧ p ≠ 2}, (1 - (1 / (((p : ℕ) : ℝ) - 1)) ^ 2)

/-- A156874: the number of Sophie Germain primes `<= n`, i.e. the number of primes `p` with
`1 <= p <= n` for which `2 * p + 1` is prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun p : ℕ => p.Prime ∧ (2 * p + 1).Prime)).card

/-- Hardy-Littlewood conjecture as recorded in A156874:
`a(n) ~ 2 * C2 * n / (log n)^2`, where `C2` is the twin prime constant. -/
theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => 2 * twinPrimeConstant * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
  sorry

end OMA.S_oeis_a156874
