import Mathlib

/-!
# Generalized wreath products of commutative algebras with Hopf algebras
https://mathoverflow.stackexchange.com/questions/460340

Representability for an arbitrary cocommutative coalgebra, expressed by a universal element.
-/
namespace OMA.S_mo_460340
universe u

theorem main : ∀ (k A C : Type u) [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup C] [Module k C] [Coalgebra k C] [Coalgebra.IsCocomm k C],
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra k T)
      (η : A →ₐ[k] WithConv (C →ₗ[k] T)),
      ∀ (B : Type u) [CommRing B] [Algebra k B] (f : A →ₐ[k] WithConv (C →ₗ[k] B)),
        ∃! h : T →ₐ[k] B, ∀ a c, h ((η a).ofConv c) = (f a).ofConv c := by sorry
end OMA.S_mo_460340
