import Mathlib

/-!
Source: https://mathoverflow.net/questions/120273

The question asks for a criterion for flatness of a local k-algebra map S → R
in terms of the induced transformation of functors on local Artinian k-algebras
with residue field k. The map is assumed finite as permitted in the question.
The proof works for Noetherian local S, which includes the proposed completions.

A k-algebra map from a local k-algebra to k identifies its residue field with k.
The homomorphism S → R is given by the S-algebra structure on R and compatibility
with the k-algebra structures. Given a point S → B of the target functor, we
represent the fiber over this point on local Artinian k-algebras under B.
The universal mapping property is written on hom sets: maps from the representing
T correspond to maps from R whose restriction to S agrees with the prescribed
point after base change. The criterion requires the representing T to be finite
and flat over B, and the conclusion is flatness of R as an S-module.

The MathOverflow answer proposes this representability criterion.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_120273

def Artin (k B : Type) [Field k] [CommRing B] [Algebra k B] : Prop :=
  IsLocalRing B ∧ IsArtinianRing B ∧ Nonempty (B →ₐ[k] k)

def FlatFibers {k S R : Type} [Field k] [CommRing S] [CommRing R]
    [Algebra k S] [Algebra k R] (φ : S →ₐ[k] R) : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra k B], Artin k B → ∀ ξ : S →ₐ[k] B,
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra k T)
      (j : B →ₐ[k] T) (r : R →ₐ[k] T),
      Artin k T ∧ r.comp φ = j.comp ξ ∧
      (letI := j.toRingHom.toAlgebra
       Module.Finite B T ∧ Module.Flat B T) ∧
      ∀ (D : Type) [CommRing D] [Algebra k D], Artin k D →
        ∀ (b : B →ₐ[k] D) (a : R →ₐ[k] D), a.comp φ = b.comp ξ →
          ∃! u : T →ₐ[k] D, u.comp j = b ∧ u.comp r = a

theorem main :
    ∀ (k S R : Type) [Field k] [CommRing S] [CommRing R]
      [Algebra k S] [Algebra k R] [Algebra S R] [IsScalarTower k S R]
      [IsLocalRing S] [IsLocalRing R] [IsLocalHom (algebraMap S R)]
      [IsNoetherianRing S] [Module.Finite S R],
      Nonempty (S →ₐ[k] k) → Nonempty (R →ₐ[k] k) →
      FlatFibers (IsScalarTower.toAlgHom k S R) → Module.Flat S R := by
  sorry

end OMA.S_mo_120273
