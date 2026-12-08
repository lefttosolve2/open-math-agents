import Mathlib

/-!
# A generalization of the Spanier-Whitehead construction

Source: https://mathoverflow.net/questions/207014
Credit: @bufoproover

Spanier-Whitehead stabilization formally inverts a chosen endofunctor `Ω` on
a category `C`. Its objects are pairs `(A, n)` with `A` an object of `C` and
`n` an integer. The morphisms from `(A, n)` to `(B, m)` are the colimit of
`Hom_C(Ω^(n+k) A, Ω^(m+k) B)` over natural numbers `k` large enough that both
exponents are nonnegative, with transition maps induced by `Ω`. The source
takes the reflection into categories with an invertible endofunctor as the
starting point for two analogous questions.

Let `CatE` be the category of small categories with a chosen endofunctor.
The objects and hom types of each small category lie in the same fixed but
arbitrary universe. A morphism from `(C, S)` to `(D, T)` is a functor
`H : C ⥤ D` with `S ⋙ H = H ⋙ T`, an equality of functors rather than a
natural isomorphism. The Lean encoding uses functors from the one-object
category of the free monoid on one generator. The chosen endofunctor is the
image of the generator, the additive natural number `1`. Naturality at the
generator is exactly strict commutation with the chosen endofunctors and
implies naturality at all its powers.

Consider two full subcategories of `CatE`:
* Those `(C, S)` for which one endofunctor `F` satisfies `F ⊣ S ⊣ F`.
* Those `(C, S)` for which endofunctors `F` and `G` satisfy `F ⊣ S ⊣ G`,
  with no requirement that `F` and `G` be distinct.

The adjoints and adjunctions need only exist. They are not chosen as part of
the objects or preserved as extra data by the morphisms. Are both full
subcategories reflective in `CatE`, and if so, how can their reflectors be
characterized? The statement records the affirmative existence claim for
both. A reflector is a left adjoint to the corresponding full inclusion,
with unit universal among maps into that subcategory.
-/

namespace OMA.S_mo_207014

open CategoryTheory

abbrev CatE.{u} := SingleObj (Multiplicative ℕ) ⥤ Cat.{u, u}

abbrev underlyingCategory.{u} (X : CatE.{u}) : Cat.{u, u} :=
  X.obj (SingleObj.star (Multiplicative ℕ))

def chosenEndofunctor.{u} (X : CatE.{u}) :
    underlyingCategory X ⥤ underlyingCategory X :=
  Cat.Hom.toFunctor (X.map
    (show SingleObj.star (Multiplicative ℕ) ⟶ SingleObj.star (Multiplicative ℕ)
      from Multiplicative.ofAdd (1 : ℕ)))

def frobenius.{u} : ObjectProperty CatE.{u} := fun X =>
  ∃ F : underlyingCategory X ⥤ underlyingCategory X,
    Nonempty (F ⊣ chosenEndofunctor X) ∧
    Nonempty (chosenEndofunctor X ⊣ F)

def bothAdjoints.{u} : ObjectProperty CatE.{u} := fun X =>
  ∃ (F G : underlyingCategory X ⥤ underlyingCategory X),
    Nonempty (F ⊣ chosenEndofunctor X) ∧
    Nonempty (chosenEndofunctor X ⊣ G)

def reflectorExistence.{u} : Prop :=
  Nonempty (Reflective (ObjectProperty.ι frobenius.{u})) ∧
  Nonempty (Reflective (ObjectProperty.ι bothAdjoints.{u}))

theorem main : reflectorExistence := by
  sorry

end OMA.S_mo_207014
