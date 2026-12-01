import Mathlib

/-!
# Relative periods and symmetry drift

Source: https://arxiv.org/abs/2610.37990, Proposition 2.
Authors: Francisco J. Muñoz and Juan Carlos Nuño.

If an evolution and a symmetry commute and a relative return time divides
the full period, successive relative returns follow successive symmetry
iterates, and the full period is the product of the relative return time and
the symmetry period of the state. The paper's additional group-order assertion
is omitted.
-/

namespace OMA.S_arxiv_2610_37990

theorem main : ∀ {X : Type*} (f h : X → X) (x : X) (T : ℕ),
    T ≠ 0 → Function.Commute f h → f^[T] x = h x →
    T ∣ Function.minimalPeriod f x →
    (∀ k : ℕ, f^[T * k] x = h^[k] x) ∧
    Function.minimalPeriod f x = T * Function.minimalPeriod h x := by
  sorry

end OMA.S_arxiv_2610_37990