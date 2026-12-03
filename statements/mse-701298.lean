import Mathlib

/-!
# A ring automorphism of F[x] preserves irreducibility

The question asks for a proof that a ring isomorphism `Φ : F[x] → F[x]` fixing `F` preserves irreducibility:
`f` is irreducible iff `Φ(f)` is.
Formalized here: for any ring automorphism `Φ` of `F[x]` (the fixing of `F` is not needed).

Source: https://math.stackexchange.com/questions/701298
-/

namespace OMA.S_mse_701298

theorem main : ∀ (F : Type) [Field F] (Φ : Polynomial F ≃+* Polynomial F) (f : Polynomial F),
    Irreducible (Φ f) ↔ Irreducible f := by
  sorry

end OMA.S_mse_701298
