import Mathlib

namespace OMA.S_mo_140773

/-- For n=1, the quartic Q(t)=t⁴−t³−t²−t+1 and the reducible
P(t)=−t⁴+2t³ satisfy the reciprocal identity in the question. This
formalizes only the explicit polynomial identity and the displayed
factorization; it does not establish the Salem property of Q, so it is
not asserted here as a complete counterexample.

Source: https://mathoverflow.net/questions/140773
Formalization: Pointwise polynomial identities over the integers. -/
theorem main : ∀ t : ℤ,
    (1-t)*(t^4-t^3-t^2-t+1) = t*(-t^4+2*t^3)-(-1+2*t) ∧
    -t^4+2*t^3 = t^3*(2-t) := by
  sorry

end OMA.S_mo_140773