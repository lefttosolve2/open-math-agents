import Mathlib

/-!
# A zero orthogonal complement need not imply density in a Hilbert C*-module

Source: https://mathoverflow.net/questions/76969

In the standard Hilbert module of a commutative unital C*-algebra over itself
(with inner product `star f * g`), a proper closed ideal can have zero orthogonal
complement. The example uses complex-valued continuous functions on the
one-point compactification of the natural numbers.
-/

namespace OMA.S_mo_76969

theorem main :
    ∃ I : Ideal C(OnePoint ℕ, ℂ),
      IsClosed (I : Set C(OnePoint ℕ, ℂ)) ∧ ¬ Dense (I : Set C(OnePoint ℕ, ℂ)) ∧
      ∀ g : C(OnePoint ℕ, ℂ), (∀ f ∈ I, star f * g = 0) → g = 0 := by
  sorry

end OMA.S_mo_76969
