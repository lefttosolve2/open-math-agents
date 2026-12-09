import Mathlib

/-!
# On cofibrations of simplicially enriched categories

Source: https://mathoverflow.net/questions/333398

Given a strict 2-category `C` (modeled as a `Cat`-enriched category) and its underlying
1-category `C_1` viewed as a locally discrete strict 2-category (keeping only identity 2-cells),
applying the nerve functor `N : Cat ⥤ SSet` on each hom-category yields a simplicial functor
`N_2(i) : N_2(C_1) ⟶ N_2(C)` in `Cat_Δ`.

In the Joyal-enriched (and Bergner) model structure on `Cat_Δ`, the trivial fibrations are the
simplicial functors that are surjective on objects and whose maps on hom-simplicial-sets have
the right lifting property with respect to all boundary inclusions `∂Δ[n] ⟶ Δ[n]` (equivalently,
all monomorphisms in `SSet`), and the cofibrations are the simplicial functors having the left
lifting property against all trivial fibrations.

This file states both answers to MathOverflow 333398:
1. `N_2(i)` is not in general a cofibration in `Cat_Δ`.
2. Whenever every non-discrete hom-category `a ⟶[Cat] b` of `C` is isolated from non-identity
   1-morphisms entering `a` or leaving `b`, `N_2(i)` is a cofibration in `Cat_Δ` (and non-locally-
   discrete strict 2-categories satisfying this sufficient condition exist).
-/

namespace OMA.S_mo_333398

open CategoryTheory MonoidalCategory

/-- The monoidal structure on `nerveFunctor : Cat ⥤ SSet` from finite product preservation. -/
noncomputable instance nerveFunctorMonoidal : nerveFunctor.{0, 0}.Monoidal :=
  Functor.Monoidal.ofChosenFiniteProducts nerveFunctor.{0, 0}

/-- The endofunctor `Cat.objects ⋙ typeToCat : Cat ⥤ Cat` keeping objects and only identity
morphisms. -/
abbrev discHomFunctor : Cat.{0, 0} ⥤ Cat.{0, 0} :=
  Cat.objects.{0, 0} ⋙ typeToCat.{0}

noncomputable instance discHomFunctorMonoidal : discHomFunctor.Monoidal :=
  letI : Cat.objects.{0, 0}.IsRightAdjoint := Cat.typeToCatObjectsAdj.isRightAdjoint
  letI : typeToCat.{0}.IsRightAdjoint := Cat.connectedComponentsTypeToCatAdj.isRightAdjoint
  Functor.Monoidal.ofChosenFiniteProducts discHomFunctor

/-- The composite monoidal functor `discHomFunctor ⋙ nerveFunctor : Cat ⥤ SSet`. -/
abbrev discNerveFunctor : Cat.{0, 0} ⥤ SSet.{0} :=
  discHomFunctor ⋙ nerveFunctor.{0, 0}

/-- The natural transformation `N(Discrete(Ob X)) ⟶ N(X)` induced by the counit of
`typeToCat ⊣ Cat.objects`. -/
noncomputable def discNerveToNerve : discNerveFunctor ⟶ nerveFunctor.{0, 0} :=
  Functor.whiskerRight Cat.typeToCatObjectsAdj.counit nerveFunctor.{0, 0} ≫
    (Functor.leftUnitor nerveFunctor.{0, 0}).hom

/-- Underlying object of `TransportEnrichment discNerveFunctor C`. -/
def unTransportDisc {C : Type} (x : TransportEnrichment discNerveFunctor C) : C := x

/-- The simplicial functor `N_2(i) : N_2(C_1) ⟶ N_2(C)` induced on nerves of hom-categories by
the canonical inclusion of the underlying 1-category into a strict 2-category `C`. -/
noncomputable def nerve2Incl (C : Type) [EnrichedCategory Cat.{0, 0} C] :
    EnrichedFunctor SSet.{0}
      (TransportEnrichment discNerveFunctor C)
      (TransportEnrichment nerveFunctor.{0, 0} C) where
  obj x := x
  map x y := discNerveToNerve.app (unTransportDisc x ⟶[Cat.{0, 0}] unTransportDisc y)
  map_id x :=
    (Category.assoc _ _ _).trans
      ((congrArg (Functor.LaxMonoidal.ε discNerveFunctor ≫ ·)
          (discNerveToNerve.naturality (eId Cat.{0, 0} (unTransportDisc x)))).trans
        (((Category.assoc _ _ _).symm).trans
          (congrArg (· ≫ nerveFunctor.{0, 0}.map (eId Cat.{0, 0} (unTransportDisc x)))
            (NatTrans.IsMonoidal.unit (τ := discNerveToNerve)))))
  map_comp x y z :=
    (Category.assoc _ _ _).trans
      ((congrArg (Functor.LaxMonoidal.μ discNerveFunctor _ _ ≫ ·)
          (discNerveToNerve.naturality
            (eComp Cat.{0, 0} (unTransportDisc x) (unTransportDisc y) (unTransportDisc z)))).trans
        (((Category.assoc _ _ _).symm).trans
          ((congrArg (· ≫ nerveFunctor.{0, 0}.map
                (eComp Cat.{0, 0} (unTransportDisc x) (unTransportDisc y) (unTransportDisc z)))
              (NatTrans.IsMonoidal.tensor (τ := discNerveToNerve) _ _)).trans
            (Category.assoc _ _ _))))

/-- A simplicial functor `p : D ⟶ E` is a trivial fibration in the Joyal-enriched (and Bergner)
model structure on `Cat_Δ` iff it is surjective on objects and each hom-space map has the right
lifting property with respect to all boundary inclusions `∂Δ[n] ⟶ Δ[n]`. -/
def IsCatDeltaTrivialFibration {D E : Type} [EnrichedCategory SSet.{0} D]
    [EnrichedCategory SSet.{0} E] (p : EnrichedFunctor SSet.{0} D E) : Prop :=
  Function.Surjective p.obj ∧
  ∀ x y : D, SSet.modelCategoryQuillen.I.rlp (p.map x y)

/-- A simplicial functor `i : A ⟶ B` is a cofibration in the Joyal-enriched model structure on
`Cat_Δ` iff it has the left lifting property against every trivial fibration `p : D ⟶ E`. -/
def IsCatDeltaCofibration {A B : Type} [EnrichedCategory SSet.{0} A]
    [EnrichedCategory SSet.{0} B] (i : EnrichedFunctor SSet.{0} A B) : Prop :=
  ∀ (D E : Type) [EnrichedCategory SSet.{0} D] [EnrichedCategory SSet.{0} E]
    (p : EnrichedFunctor SSet.{0} D E),
    IsCatDeltaTrivialFibration p →
    ∀ (u : EnrichedFunctor SSet.{0} A D) (v : EnrichedFunctor SSet.{0} B E),
      u.comp SSet.{0} p = i.comp SSet.{0} v →
      ∃ l : EnrichedFunctor SSet.{0} B D,
        i.comp SSet.{0} l = u ∧ l.comp SSet.{0} p = v

/-- A strict 2-category `C` has isolated non-discrete hom-categories if whenever `a ⟶[Cat] b`
contains a non-identity 2-cell, there are no non-identity 1-morphisms entering `a` or leaving
`b`, and the endomorphism hom-categories at `a` and `b` are trivial. -/
def HasIsolatedNonDiscreteHoms (C : Type) [EnrichedCategory Cat.{0, 0} C] : Prop :=
  ∀ a b : C,
    (∃ (f g : (a ⟶[Cat.{0, 0}] b)) (η : f ⟶ g), ¬ ∃ h : f = g, η = eqToHom h) →
    (∀ c : C, c ≠ a → IsEmpty (c ⟶[Cat.{0, 0}] a)) ∧
    (∀ f : (a ⟶[Cat.{0, 0}] a), f = (eId Cat.{0, 0} a).toFunctor.obj ⟨⟨()⟩⟩) ∧
    (∀ (f g : (a ⟶[Cat.{0, 0}] a)) (η : f ⟶ g), ∃ h : f = g, η = eqToHom h) ∧
    (∀ c : C, c ≠ b → IsEmpty (b ⟶[Cat.{0, 0}] c)) ∧
    (∀ g : (b ⟶[Cat.{0, 0}] b), g = (eId Cat.{0, 0} b).toFunctor.obj ⟨⟨()⟩⟩) ∧
    (∀ (f g : (b ⟶[Cat.{0, 0}] b)) (η : f ⟶ g), ∃ h : f = g, η = eqToHom h)

/-- Answers to MathOverflow 333398:
1. `N_2(i) : N_2(C_1) ⟶ N_2(C)` is not in general a cofibration in `Cat_Δ`.
2. Whenever `C` has isolated non-discrete hom-categories (`HasIsolatedNonDiscreteHoms C`),
   `N_2(i)` is a cofibration in `Cat_Δ`.
3. Non-locally-discrete strict 2-categories satisfying `HasIsolatedNonDiscreteHoms` exist. -/
theorem main :
    (¬ ∀ (C : Type) [EnrichedCategory Cat.{0, 0} C],
      IsCatDeltaCofibration (nerve2Incl C)) ∧
    (∀ (C : Type) [EnrichedCategory Cat.{0, 0} C],
      HasIsolatedNonDiscreteHoms C →
        IsCatDeltaCofibration (nerve2Incl C)) ∧
    (∃ (C : Type) (_ : EnrichedCategory Cat.{0, 0} C),
      HasIsolatedNonDiscreteHoms C ∧
      ∃ (a b : C) (f g : (a ⟶[Cat.{0, 0}] b)) (η : f ⟶ g),
        ¬ ∃ h : f = g, η = eqToHom h) := by
  sorry

end OMA.S_mo_333398
