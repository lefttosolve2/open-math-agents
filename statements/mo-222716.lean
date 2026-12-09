import Mathlib

/-!
# Closed range of polynomial-coefficient differential operators on Schwartz space

Source: https://mathoverflow.net/questions/222716
Credit: @Whamp

We use complex-valued Schwartz functions on real coordinate space. A finite list of
coordinate directions specifies a mixed partial derivative, and an empty list gives
the term of order zero. A finite sum of these derivatives with polynomial coefficients
describes an operator of finite order. Closedness is in the Schwartz space topology.
-/

namespace OMA.S_mo_222716

theorem main : ∀ (n terms : ℕ) (directions : Fin terms → List (Fin n))
    (coeff : Fin terms → MvPolynomial (Fin n) ℂ),
    IsClosed {g : SchwartzMap (Fin n → ℝ) ℂ |
      ∃ f : SchwartzMap (Fin n → ℝ) ℂ, ∀ x : Fin n → ℝ,
        g x = ∑ j : Fin terms, (coeff j).eval (fun i => (x i : ℂ)) *
          iteratedFDeriv ℝ (directions j).length f x
            (fun k => Pi.single ((directions j).get k) 1)} := by
  sorry

end OMA.S_mo_222716
