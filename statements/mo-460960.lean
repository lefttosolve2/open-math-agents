import Mathlib.RingTheory.PowerSeries.Exp

/-!
# R-recursion for OEIS A249833

Source: https://mathoverflow.net/questions/460960
Sequence: https://oeis.org/A249833

Question (MathOverflow 460960). Let `A(x)` be the exponential generating function of OEIS A249833,
satisfying `A(0) = 1` and `A'(x) = A(x) + A(x)^2 * log(A(x))`, and define `R(n, q)` by
`R(0, q) = 1` and `R(n + 1, q) = R(n, q + 1) + (q + 1) * ∑ j ∈ range (q + 1), choose q j * R(n, j)`.
Then `R(n - 1, 0) = n! * [x^n] A(x)` for all `n ≥ 1`.
-/

open scoped BigOperators

namespace OMA.S_mo_460960

/-- The recursive array `R(n, q)`. -/
def R : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, q => R n (q + 1) + (q + 1) * ∑ j ∈ Finset.range (q + 1), q.choose j * R n j

/-- The formal power series `log(1 + X) = ∑_{n ≥ 1} (-1)^{n+1} X^n / n`. -/
noncomputable def logOneAdd : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (-1 : ℚ) ^ (n + 1) / (n : ℚ)

/-- For every `n ≥ 1`, `R(n - 1, 0)` equals the `n`-th coefficient `n! * [x^n] A(x)` of the
exponential generating function `A` satisfying `A(0) = 1` and `A' = A + A^2 * log(A)`. -/
theorem main :
    ∀ A : PowerSeries ℚ, A.constantCoeff = 1 →
      PowerSeries.derivative (R := ℚ) A = A + A ^ 2 * logOneAdd.subst (A - 1) →
      ∀ n : ℕ, 1 ≤ n → (R (n - 1) 0 : ℚ) = (n.factorial : ℚ) * PowerSeries.coeff n A := by
  sorry

end OMA.S_mo_460960
