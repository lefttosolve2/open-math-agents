import Mathlib

/-!
# The consecutive-coefficient ratio for OEIS A251581

Source: OEIS A251581, https://oeis.org/A251581.
The sequence has constant term 1 and generating series satisfying
`A(x) = A(x^2+2*x^3)/(1-x)`.
-/

namespace OMA.S_oeis_a251581

open Filter PowerSeries
open scoped Topology

theorem main :
    ∀ A : PowerSeries ℝ, constantCoeff A = 1 →
      (1-X)*A = A.subst (monomial 2 (1:ℝ) + monomial 3 (2:ℝ)) →
      Tendsto (fun n : ℕ => coeff (n+1) A / coeff n A) atTop (𝓝 2) := by
  sorry

end OMA.S_oeis_a251581
