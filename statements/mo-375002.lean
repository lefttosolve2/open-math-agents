import Mathlib

/-!
# The least threshold for sqrt(x) log(x)^3 / (8 pi) > |pi(x) - li(x)| is not 13

Source: https://mathoverflow.net/questions/375002
Credit: @t1c1

The question studies F_n(x) = sqrt(x) log(x)^n / (8 pi) - |pi(x) - li(x)| and reports, for each n, the
number a such that F_n(x) > 0 for all x >= a, giving the sequence 2657, 41, 13, 7, 5, 5, ...
For n = 3 it states that this number is 13. `main` states exactly that: 13 is the least real a > 1
with F_3(x) > 0 for all x >= a. Here pi(x) is `Nat.primeCounting ⌊x⌋₊` and li is the logarithmic
integral, written for x > 1 by its classical series li(x) = γ + log (log x) + sum_{k >= 1} (log x)^k / (k k!).
-/

namespace OMA.S_mo_375002

/-- The logarithmic integral `li x` for `x > 1`, by the classical series
`γ + log (log x) + ∑_{k ≥ 1} (log x) ^ k / (k * k!)`. -/
noncomputable def li (x : ℝ) : ℝ :=
  Real.eulerMascheroniConstant + Real.log (Real.log x) +
    ∑' k : ℕ, Real.log x ^ (k + 1) / (((k : ℝ) + 1) * ((k + 1).factorial : ℝ))

/-- `F n x = sqrt x * (log x) ^ n / (8 * π) - |π(x) - li x|`, where `π(x)` counts the primes `≤ x`. -/
noncomputable def F (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt x * Real.log x ^ n / (8 * Real.pi) - |(Nat.primeCounting ⌊x⌋₊ : ℝ) - li x|

theorem main : IsLeast {a : ℝ | 1 < a ∧ ∀ x : ℝ, a ≤ x → 0 < F 3 x} 13 := by
  sorry

end OMA.S_mo_375002
