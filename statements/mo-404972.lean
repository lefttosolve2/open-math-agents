import Mathlib

/-!
# Separable algebras and separably closed local rings (a.k.a strictly Henselian local rings)

Source: https://mathoverflow.net/questions/404972
Credit: @marcusbuffett

The diagonal algebra over a ring is a counterexample even with the
stronger finite étale condition: two copies of the base ring form a
finite étale algebra, and the diagonal is injective and not
surjective. This construction works over every nonzero commutative
ring, so in particular over any strictly Henselian local ring.
-/

namespace OMA.S_mo_404972



theorem main :
  ∀ (R : Type) [CommRing R] [Nontrivial R],
    Algebra.Etale R (Bool → R) ∧ Module.Finite R (Bool → R) ∧
      Function.Injective (algebraMap R (Bool → R)) ∧
      ¬ Function.Surjective (algebraMap R (Bool → R)) := by
  sorry

end OMA.S_mo_404972
