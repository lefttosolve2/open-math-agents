import Mathlib

/-!
# Weak equivalences for Waldhausen category and exact category

Source: https://mathoverflow.net/questions/495082
Credit: @bufoproover

Is every exact category with weak equivalences in the sense of Schlichting a
Waldhausen category in the sense of Rognes, with the inflations as cofibrations
and with the same objects and the given weak equivalences as the subcategory
of weak equivalences?

An exact category here is an additive category with an isomorphism-closed
class of distinguished kernel–cokernel pairs. The first and second maps of
these pairs are the inflations and deflations, respectively. Both classes
contain all identities and are closed under composition. Pushouts of
inflations along arbitrary maps exist and are inflations, and pullbacks of
deflations along arbitrary maps exist and are deflations.

The weak equivalences contain all identities and are closed under
isomorphisms of arrows, retracts of arrows, composition, pushout along
inflations, and pullback along deflations. They satisfy two out of three for
each composable pair and its composite. In particular, they contain all
isomorphisms.

The required Waldhausen gluing condition is that for every map between spans
`B ← A → D` and `B' ← A' → D'`, with `A → B` and `A' → B'` inflations
and all three component maps weak equivalences, the induced map of pushouts
is a weak equivalence. There is no restriction on the other legs of the spans.
The comparison is specified by its composites with the two pushout
inclusions, and the statement applies to any choices of pushouts. The theorem
states the affirmative answer, without an additional factorization hypothesis.
-/

namespace OMA.S_mo_495082

open CategoryTheory CategoryTheory.Limits

variable {C : Type*} [Category C]

def WaldhausenGluing (I W : MorphismProperty C) : Prop :=
  ∀ {A B D A' B' D' P P' : C}
    (i : A ⟶ B) (f : A ⟶ D) (i' : A' ⟶ B') (f' : A' ⟶ D')
    (j : B ⟶ P) (k : D ⟶ P) (j' : B' ⟶ P') (k' : D' ⟶ P')
    (a : A ⟶ A') (b : B ⟶ B') (d : D ⟶ D') (m : P ⟶ P'),
    I i → I i' →
    IsPushout i f j k → IsPushout i' f' j' k' →
    i ≫ b = a ≫ i' → f ≫ d = a ≫ f' →
    W a → W b → W d →
    j ≫ m = b ≫ j' → k ≫ m = d ≫ k' → W m

def SchlichtingWeakEquivalences (I D W : MorphismProperty C) : Prop :=
  W.ContainsIdentities ∧ W.RespectsIso ∧ W.IsStableUnderRetracts ∧
  W.IsStableUnderComposition ∧ W.HasTwoOutOfThreeProperty ∧
  (∀ {X Y Z T : C} (i : X ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ T) (j : Z ⟶ T),
    IsPushout i f g j → I i → W f → W g) ∧
  (∀ {X Y Z T : C} (i : X ⟶ Y) (g : X ⟶ Z) (f : Y ⟶ T) (p : Z ⟶ T),
    IsPullback i g f p → D p → W f → W g)

variable [Preadditive C]

def inflations (E : ObjectProperty (ShortComplex C)) : MorphismProperty C := by
  intro X Y i
  exact ∃ (Z : C) (p : Y ⟶ Z) (h : i ≫ p = 0), E (ShortComplex.mk i p h)

def deflations (E : ObjectProperty (ShortComplex C)) : MorphismProperty C := by
  intro Y Z p
  exact ∃ (X : C) (i : X ⟶ Y) (h : i ≫ p = 0), E (ShortComplex.mk i p h)

def IsQuillenExactStructure (E : ObjectProperty (ShortComplex C)) : Prop :=
  E.IsClosedUnderIsomorphisms ∧
  (∀ S : ShortComplex C, E S →
    Nonempty (IsLimit (KernelFork.ofι S.f S.zero)) ∧
    Nonempty (IsColimit (CokernelCofork.ofπ S.g S.zero))) ∧
  (inflations E).ContainsIdentities ∧ (deflations E).ContainsIdentities ∧
  (inflations E).IsStableUnderComposition ∧ (deflations E).IsStableUnderComposition ∧
  (∀ {X Y Z : C} (i : X ⟶ Y) (f : X ⟶ Z), inflations E i → HasPushout i f) ∧
  (inflations E).IsStableUnderCobaseChange ∧
  (∀ {X Y Z : C} (p : Y ⟶ X) (f : Z ⟶ X), deflations E p → HasPullback p f) ∧
  (deflations E).IsStableUnderBaseChange

theorem main :
    ∀ [HasFiniteBiproducts C] (E : ObjectProperty (ShortComplex C))
      (W : MorphismProperty C),
      IsQuillenExactStructure E →
      SchlichtingWeakEquivalences (inflations E) (deflations E) W →
      WaldhausenGluing (inflations E) W := by
  sorry

end OMA.S_mo_495082
