import Mathlib

/-!
# A weakly symmetric Frobenius algebra whose trace has f(xy) = 0 but f(yx) != 0
Source: https://mathoverflow.net/questions/355250
The asker asks whether, for a weakly symmetric Frobenius algebra with trace f, one always has
f(xy) = s_{x,y} f(yx) with s_{x,y} nonzero.  This is false.  We exhibit a 4-dimensional local
algebra over the rationals (the quotient of the free algebra on x, y by x^2, y^2, and x y = 2 y x),
which is Frobenius with trace f = coefficient of xy.  Being local it has a unique indecomposable
projective, itself, and a local Frobenius algebra is weakly symmetric (top and socle are both the
simple module).  There are elements a, b with f(a b) = 0 but f(b a) != 0.
Frobenius condition used: the kernel of f contains no nonzero right ideal.
-/

namespace OMA.S_mo_355250

theorem main :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra ℚ A) (_ : Module.Finite ℚ A) (f : A →ₗ[ℚ] ℚ),
      IsLocalRing A ∧
      (∀ I : Submodule Aᵐᵒᵖ A, (∀ x ∈ I, f x = 0) → I = ⊥) ∧
      ∃ a b : A, f (a * b) = 0 ∧ f (b * a) ≠ 0 := by
  sorry

end OMA.S_mo_355250
