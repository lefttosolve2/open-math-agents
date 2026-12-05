import Mathlib

/-!
# Left multiplication Fréchet Differentiable

Source: https://mathoverflow.net/questions/252077
Credit: @marcusbuffett

The displayed coefficient equation is interpreted as asking for a continuous
scalar multiplier taking all the coefficients of one family to those of
the other, with the Moore–Penrose convention at zero. Even smooth families
for which the coefficient equation is solvable at every parameter can force
a discontinuous multiplier.
-/

namespace OMA.S_mo_252077

open scoped BigOperators

theorem main :
    ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] (e : HilbertBasis ℕ ℝ H),
      ∃ φ ψ : ℝ → H,
        ContDiff ℝ ⊤ φ ∧ ContDiff ℝ ⊤ ψ ∧
        (∀ z : ℝ, ∃ a : ℝ, ∀ i, a * e.repr (φ z) i = e.repr (ψ z) i) ∧
        ¬ ∃ a : ℝ → ℝ, Continuous a ∧
          ∀ (z : ℝ) (i : ℕ), a z * e.repr (φ z) i = e.repr (ψ z) i := by
  sorry

end OMA.S_mo_252077
