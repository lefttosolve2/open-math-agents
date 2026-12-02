import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.NumberTheory.Divisors

open scoped BigOperators

namespace OMA.S_oeis_a236024

/-- The gamma deviation from primality used to order the composite numbers.
The two logarithm bases are expressed by change of base. -/
noncomputable def gammaDeviation (n : ℕ) : ℝ :=
  Real.log ((n : ℝ) + 1) / Real.log 2 -
    Real.log (∑ d ∈ n.divisors, (d : ℝ)) / Real.log (n.divisors.card : ℝ)

/-- A composite number exceeding every composite of strictly smaller
gamma deviation. A236022 orders the composites by increasing gamma deviation
and conjectures distinct deviations, so this compares exactly the earlier
terms under its ordering convention. -/
def IsGammaRecord (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧
    ∀ m : ℕ, 1 < m → ¬ m.Prime → gammaDeviation m < gammaDeviation n → m < n

/-- The gamma-deviation records are 10 and the squares of primes.
Sources https://oeis.org/A236024 and https://oeis.org/A236022 -/
theorem main :
    ∀ n : ℕ, IsGammaRecord n ↔ n = 10 ∨ ∃ p : ℕ, p.Prime ∧ n = p ^ 2 := by
  sorry

end OMA.S_oeis_a236024
