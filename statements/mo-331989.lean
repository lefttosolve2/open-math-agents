import Mathlib

namespace OMA.S_mo_331989

open AlgebraicGeometry CategoryTheory Opposite

/--
MathOverflow 331989 asks whether locally closed subsets are the most general subsets of a scheme
`X` that can be endowed with a scheme structure so that the inclusion map upgrades to a morphism
of schemes `f : U ⟶ X` with `𝒪_X ⟶ f_* 𝒪_U` surjective, and in the unanswered edit asks whether
there is such an example that is not a monomorphism in the category of schemes.

This statement settles both readings of inclusion map simultaneously:
1. (Injective underlying map) There exist schemes `X U : Scheme.{0}` and a morphism `f : U ⟶ X`
   such that `f` is injective on underlying sets, `Set.range f` is not locally closed in `X`,
   `𝒪_X ⟶ f_* 𝒪_U` is surjective on sections over every open set and on every stalk, and `f` is
   not a monomorphism in `Scheme.{0}`.
2. (Topological subspace embedding) Every morphism `f : U ⟶ X` in `Scheme.{0}` whose underlying
   map is a topological embedding and for which `𝒪_X ⟶ f_* 𝒪_U` is surjective on every stalk is
   a monomorphism in `Scheme.{0}`.

Source: https://mathoverflow.net/questions/331989
-/
theorem main :
    (∃ (X U : Scheme.{0}) (f : U ⟶ X),
      Function.Injective f ∧
      ¬ IsLocallyClosed (Set.range f) ∧
      (∀ V : X.Opens, Function.Surjective (f.app V)) ∧
      (∀ x : X, Function.Surjective
        ((TopCat.Presheaf.stalkFunctor CommRingCat x).map f.toLRSHom.c)) ∧
      ¬ Mono f) ∧
    (∀ (X U : Scheme.{0}) (f : U ⟶ X),
      Topology.IsEmbedding f →
      (∀ x : X, Function.Surjective
        ((TopCat.Presheaf.stalkFunctor CommRingCat x).map f.toLRSHom.c)) →
      Mono f) := by
  sorry

end OMA.S_mo_331989
