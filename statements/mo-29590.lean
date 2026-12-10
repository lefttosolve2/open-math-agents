import Mathlib

namespace OMA.S_mo_29590

/-!
MathOverflow 29590: A condition that implies commutativity (Jacobson's theorem, n = 3)
https://mathoverflow.net/questions/29590

If `R` is a ring in which `x ^ 3 = x` for every `x ∈ R`, then `R` is commutative:
`x * y = y * x` for all `x, y ∈ R`.
-/

theorem main :
    ∀ (R : Type*) [Ring R],
      (∀ x : R, x ^ 3 = x) →
      ∀ x y : R, x * y = y * x := by
  sorry

end OMA.S_mo_29590
