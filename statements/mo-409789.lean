import Mathlib

/-!
# Collineations of projective planes over fields

Question (2) asks whether the description of all real projective-plane
automorphisms by projective linear transformations extends to arbitrary fields.
https://mathoverflow.net/questions/409789

A projective line is represented by a nonzero normal up to scale, with
incidence given by vanishing of the bilinear dot product.
-/

namespace OMA.S_mo_409789

abbrev Plane (K : Type) [Field K] := Projectivization K (Fin 3 → K)

theorem main :
    ∀ (K : Type) [Field K] (f : Plane K → Plane K),
      Function.Bijective f →
      (∀ l : Plane K, ∃ l' : Plane K, ∀ p : Plane K,
        Projectivization.orthogonal p l ↔ Projectivization.orthogonal (f p) l') →
      ∃ e : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K),
        f = Projectivization.map e.toLinearMap e.injective := by
  sorry

end OMA.S_mo_409789
