import Mathlib

/-! Source: https://mathoverflow.net/questions/395961 -/

namespace OMA.S_mo_395961

open Polynomial

/-- Coefficients of the differential exponential exp(D - x D²) on
polynomials. The exponential series terminates after the degree of
the input polynomial. -/
theorem main :
    let T : ℝ[X] → ℝ[X] := fun p => p.derivative - X * p.derivative.derivative
    ∀ (p : ℝ[X]),
      (∀ k > p.natDegree, T^[k] p = 0) ∧
      ∀ m : ℕ,
        (∑ k ∈ Finset.range (p.natDegree + 1), (k.factorial : ℝ)⁻¹ • T^[k] p).coeff m =
          ∑ k ∈ Finset.range (p.natDegree + 1),
            (k.factorial : ℝ)⁻¹ *
              ((∏ j ∈ Finset.range k, (1 - ((m + j : ℕ) : ℝ)) * (((m + j : ℕ) : ℝ) + 1)) *
                p.coeff (m + k)) := by sorry

end OMA.S_mo_395961
