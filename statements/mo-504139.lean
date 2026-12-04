import Mathlib

/-!
# Question on projectively cofibrant diagrams

Source: https://mathoverflow.net/questions/504139
Credit: @bufoproover

Let T be the category of topological spaces and continuous maps, and let I
be any small category. The objects of T^I are covariant functors I → T,
and its morphisms are natural transformations. A morphism θ : X → Y is a
pointwise homotopy equivalence if, at every object i of I, the component
θ_i has a continuous inverse up to homotopy on both sides. It is a
pointwise fibration if each θ_i is a Hurewicz fibration, meaning that it
has the right lifting property against z ↦ (0, z) from Z to [0,1] × Z
for every space Z in T.

A diagram F is cofibrant if, for all diagrams X and Y and all natural
transformations θ : X → Y and φ : F → Y, whenever θ is both a pointwise
homotopy equivalence and a pointwise fibration, there is a natural
transformation ξ : F → X with θ ∘ ξ = φ as natural transformations.

Now suppose that for all X, Y, θ and φ as above, assuming only that θ is a
pointwise homotopy equivalence, there is a natural transformation
ξ : F → X with θ ∘ ξ homotopic to φ as diagram maps. A diagram homotopy
from f to g is a natural transformation from the pointwise cylinder
[0,1] × F to Y whose restrictions at 0 and 1 are f and g, respectively.
The interval has its usual topology as the closed real unit interval,
and a cylinder structure map is the identity on the interval times the
corresponding structure map of F.

Does this property imply that F is cofibrant? The proposed answer is no.
-/

namespace OMA.S_mo_504139

open CategoryTheory
open scoped unitInterval

def intervalCylinder.{u} : TopCat.{u} ⥤ TopCat.{u} where
  obj Z := TopCat.of (↥unitInterval × Z)
  map f := TopCat.ofHom ((ContinuousMap.id ↥unitInterval).prodMap f.hom)
  map_id Z := by
    apply TopCat.Hom.ext
    apply ContinuousMap.ext
    intro x
    rfl
  map_comp f g := by
    apply TopCat.Hom.ext
    apply ContinuousMap.ext
    intro x
    rfl

def intervalInclusion (Z : TopCat) (t : ↥unitInterval) :
    Z ⟶ intervalCylinder.obj Z :=
  TopCat.ofHom ((ContinuousMap.const Z t).prodMk (ContinuousMap.id Z))

def IsHurewiczFibration {A B : TopCat} (p : A ⟶ B) : Prop :=
  ∀ Z : TopCat, HasLiftingProperty (intervalInclusion Z 0) p

variable {Idx : Type*} [SmallCategory Idx]

def PointwiseHomotopyEquivalence {X Y : Idx ⥤ TopCat} (θ : X ⟶ Y) : Prop :=
  ∀ i : Idx, ∃ g : Y.obj i ⟶ X.obj i,
    Nonempty (TopCat.Homotopy (θ.app i ≫ g) (𝟙 (X.obj i))) ∧
    Nonempty (TopCat.Homotopy (g ≫ θ.app i) (𝟙 (Y.obj i)))

def DiagramHomotopic {F Y : Idx ⥤ TopCat} (f g : F ⟶ Y) : Prop :=
  ∃ H : F ⋙ intervalCylinder ⟶ Y, ∀ i : Idx,
    (intervalInclusion (F.obj i) 0 ≫ H.app i = f.app i) ∧
    (intervalInclusion (F.obj i) 1 ≫ H.app i = g.app i)

def ProjectivelyCofibrant (F : Idx ⥤ TopCat) : Prop :=
  ∀ (X Y : Idx ⥤ TopCat) (θ : X ⟶ Y) (φ : F ⟶ Y),
    PointwiseHomotopyEquivalence θ →
    (∀ i : Idx, IsHurewiczFibration (θ.app i)) →
    ∃ ξ : F ⟶ X, ξ ≫ θ = φ

theorem main :
    ¬ (∀ (Idx : Type*) [SmallCategory Idx] (F : Idx ⥤ TopCat),
      (∀ (X Y : Idx ⥤ TopCat) (θ : X ⟶ Y) (φ : F ⟶ Y),
        PointwiseHomotopyEquivalence θ →
        ∃ ξ : F ⟶ X, DiagramHomotopic (ξ ≫ θ) φ) →
      ProjectivelyCofibrant F) := by
  sorry

end OMA.S_mo_504139
