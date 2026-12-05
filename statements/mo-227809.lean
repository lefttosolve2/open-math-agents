import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.NumberTheory.Real.Irrational

/-!
# Exponential sum of primes

Source: https://mathoverflow.net/questions/227809
Question by George Shakan. Formalization credit: @momiji555.

The expectation in the source is the normalized sum over the positive integers
1 <= n <= N, and Lambda is the von Mangoldt function, including prime powers.
The parameter alpha is a fixed irrational real number; convergence is in C.
For N = 0 Lean uses inverse zero = zero, which does not affect the limit.

The source comments give references for this known result (Vinogradov's
theorem); this file registers its statement and does not claim a new proof.
-/

namespace OMA.S_mo_227809

open scoped BigOperators

theorem main :
    ∀ α : ℝ, Irrational α →
      Filter.Tendsto
        (fun N : ℕ => (N : ℂ)⁻¹ *
          ∑ n ∈ Finset.Icc 1 N,
            (ArithmeticFunction.vonMangoldt n : ℂ) *
              Complex.exp (((2 * Real.pi * α * (n : ℝ) : ℝ) : ℂ) * Complex.I))
        Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_227809
