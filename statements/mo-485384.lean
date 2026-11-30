import Mathlib

/-!
# Banach algebras that are (nearly) isomorphic to their duals as bimodules

Source: https://mathoverflow.net/questions/485384

We use the complex scalar field, as is standard for Banach algebras.
-/

namespace OMA.S_mo_485384

/-- An injective continuous bimodule map to the continuous dual with norm-dense
range forces a simple unital Banach algebra to be finite-dimensional. -/
theorem main :
    ∀ (A : Type*) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
      [IsSimpleRing A] (D : A →L[ℂ] (A →L[ℂ] ℂ)),
      Function.Injective D →
      DenseRange D →
      (∀ a b x : A, D (a * b) x = D b (x * a)) →
      (∀ a b x : A, D (a * b) x = D a (b * x)) →
      FiniteDimensional ℂ A := by
  sorry

end OMA.S_mo_485384
