import Mathlib

/-!
# The affine line in a proposed counterexample to cancellation

Source: https://mathoverflow.net/questions/325896
Credit: @marcusbuffett

The proposed counterexample claims that the quotient of the two-variable
polynomial ring by the relation `y₁ ^ p + y₂ = 0` does not describe an
affine line over the algebraically closed field of characteristic `p`.
The isomorphism with the coordinate ring of the affine line fixes `y₁`
as the free coordinate and sends `y₂` to `-y₁ ^ p`. Here the two-variable
polynomial ring is written as iterated univariate polynomial rings.
-/

namespace OMA.S_mo_325896

open Polynomial

theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p],
      let relation : Polynomial (Polynomial k) := C (X ^ p) + X
      let J := Ideal.span ({relation} : Set (Polynomial (Polynomial k)))
      ∃ e : (Polynomial (Polynomial k) ⧸ J) ≃ₐ[k] Polynomial k,
        e (Ideal.Quotient.mk J (C X)) = X ∧ e (Ideal.Quotient.mk J X) = -(X ^ p) := by
  sorry

end OMA.S_mo_325896
