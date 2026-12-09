import Mathlib

/-!
# Sheaf classifier for topoi

Source: https://mathoverflow.net/questions/350309

Let `T` be a Grothendieck topos. Categories of sheaves (subtoposes / left-exact reflective
localizations) on `T` are in correspondence with Lawvere–Tierney topologies on `T`, namely
endomorphisms `j : Ω ⟶ Ω` of a subobject classifier `Ω` of `T` that preserve truth
(`truth ≫ j = truth`), are idempotent (`j ≫ j = j`), and preserve binary intersection
(`(j × j) ≫ meet = meet ≫ j`).

The question asks whether there exists a topos `Ω̲` such that geometric morphisms from `T` to `Ω̲`
are in correspondence with Lawvere–Tierney topologies on `T` for every topos `T` (a classifier of
categories of sheaves on a topos).

Conventions:
* `IsGrothendieckTopos.{u} E`: `E` is equivalent to `Sheaf J (Type u)` for some `u`-small category
  `C : Type u` and Grothendieck topology `J : GrothendieckTopology C`. Every such category has all
  finite limits and a subobject classifier.
* `GeometricMorphism T E`: an adjunction `f^* ⊣ f_*` between `f^* : E ⥤ T` and `f_* : T ⥤ E`
  whose inverse image `f^*` preserves finite limits; `geomMorphSetoid T E` identifies geometric
  morphisms whose inverse image functors are naturally isomorphic (isomorphism in the category of
  geometric morphisms `T → E`).
* `classifierMeet c`: internal conjunction `∧ : c.Ω ⨯ c.Ω ⟶ c.Ω`, the characteristic morphism of
  `⟨truth, truth⟩ : c.Ω₀ ⟶ c.Ω ⨯ c.Ω`.
* `LawvereTierneyTopology c`: morphisms `j : c.Ω ⟶ c.Ω` satisfying the three Lawvere–Tierney
  identities (canonically independent, up to bijection, of the choice of subobject classifier `c`).
* `main` states the affirmative answer in a fixed Grothendieck universe `u`: there exists a
  `u`-Grothendieck topos `E` such that for every `u`-Grothendieck topos `T` (and subobject
  classifier `c` of `T`), isomorphism classes of geometric morphisms `T → E` are in bijection with
  `LawvereTierneyTopology c`. Since any equivalence (pseudonatural or pointwise) between the
  category of geometric morphisms `T → E` and the discrete set/poset of Lawvere–Tierney topologies
  on `T` induces a bijection on isomorphism classes, refuting `main` rules out both natural and
  pointwise correspondences.
-/

namespace OMA.S_mo_350309

open CategoryTheory CategoryTheory.Limits

universe u

/-- A category `E` is a `u`-Grothendieck topos if it is equivalent to the category of
`Type u`-valued sheaves on some `u`-small site `(C, J)`. -/
def IsGrothendieckTopos (E : Type (u + 1)) [LargeCategory.{u} E] : Prop :=
  ∃ (C : Type u) (_ : SmallCategory C) (J : GrothendieckTopology C),
    Nonempty (E ≌ Sheaf J (Type u))

/-- A geometric morphism `f : T → E` consists of an inverse image functor `f^* : E ⥤ T`,
a direct image functor `f_* : T ⥤ E`, an adjunction `f^* ⊣ f_*`, and preservation of
finite limits by `f^*`. -/
structure GeometricMorphism (T : Type (u + 1)) [LargeCategory.{u} T]
    (E : Type (u + 1)) [LargeCategory.{u} E] where
  inverseImage : E ⥤ T
  directImage : T ⥤ E
  adj : inverseImage ⊣ directImage
  preservesFiniteLimits : PreservesFiniteLimits inverseImage

/-- Isomorphism equivalence relation on geometric morphisms `T → E` (natural isomorphism
of inverse image functors). -/
def geomMorphSetoid (T : Type (u + 1)) [LargeCategory.{u} T]
    (E : Type (u + 1)) [LargeCategory.{u} E] :
    Setoid (GeometricMorphism T E) where
  r f g := Nonempty (f.inverseImage ≅ g.inverseImage)
  iseqv :=
    ⟨fun f => ⟨Iso.refl f.inverseImage⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

/-- Internal conjunction `∧ : Ω ⨯ Ω ⟶ Ω` on a subobject classifier `c`, defined as the
characteristic morphism of `⟨truth, truth⟩ : Ω₀ ⟶ Ω ⨯ Ω`. -/
noncomputable def classifierMeet {T : Type (u + 1)} [LargeCategory.{u} T] [HasFiniteLimits T]
    (c : Subobject.Classifier T) : c.Ω ⨯ c.Ω ⟶ c.Ω :=
  letI : Mono c.truth := c.mono_truth
  letI : Mono (Limits.prod.lift c.truth c.truth) :=
    mono_of_mono_fac (Limits.prod.lift_fst c.truth c.truth)
  c.χ (Limits.prod.lift c.truth c.truth)

/-- A Lawvere–Tierney topology (local operator) on a category `T` with finite limits and
subobject classifier `c`: an endomorphism `j : Ω ⟶ Ω` that preserves truth, is idempotent,
and preserves binary meets. -/
structure LawvereTierneyTopology {T : Type (u + 1)} [LargeCategory.{u} T] [HasFiniteLimits T]
    (c : Subobject.Classifier T) where
  j : c.Ω ⟶ c.Ω
  truth_comp : c.truth ≫ j = c.truth
  idem : j ≫ j = j
  map_meet : Limits.prod.map j j ≫ classifierMeet c = classifierMeet c ≫ j

/-- There exists a Grothendieck topos whose incoming geometric morphisms (up to isomorphism)
are in bijection with Lawvere–Tierney topologies on every Grothendieck topos. -/
theorem main :
    ∃ (E : Type (u + 1)) (_ : LargeCategory.{u} E),
      IsGrothendieckTopos.{u} E ∧
      ∀ (T : Type (u + 1)) [LargeCategory.{u} T] [HasFiniteLimits T],
        IsGrothendieckTopos.{u} T →
        ∀ (c : Subobject.Classifier T),
          Nonempty (_root_.Quotient (geomMorphSetoid T E) ≃ LawvereTierneyTopology c) := by
  sorry

end OMA.S_mo_350309
