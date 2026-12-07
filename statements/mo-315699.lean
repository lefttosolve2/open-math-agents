import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.SmallObject.Basic

/-!
# Can a functorial factorization be modified so that it fixes the initial object?

Source: https://mathoverflow.net/questions/315699

Let `C` be a cofibrantly generated model category with functorial factorizations and let `init` be
an initial object of `C`. For each `X : C`, write `η_X : init ⟶ X` for the unique morphism and
factor `η_X` via a functorial factorization `F` of `(cofibrations C, trivialFibrations C)` as
`init ⟶ Q X ⟶ X` with `q_X : Q X ⟶ X` the trivial fibration. Assertion (A) states that for every
`X : C`, the induced morphism `Q η_X : Q init ⟶ Q X` coincides with `q_init ≫ η_{Q X}`.

Is it always possible to modify the functorial factorization of
`(cofibrations C, trivialFibrations C)`, without changing the model category structure on `C`, so
that assertion (A) holds?
-/

namespace OMA.S_mo_315699

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

/-- A model category `C` is cofibrantly generated if it is complete and cocomplete and admits
generating classes of morphisms `I` and `J` permitting the small object argument with
`I.rlp = trivialFibrations C` and `J.rlp = fibrations C`. -/
def IsCofibrantlyGenerated (C : Type 1) [LargeCategory C] [ModelCategory C] : Prop :=
  HasLimits C ∧
  HasColimits C ∧
  (∃ I : MorphismProperty C, MorphismProperty.HasSmallObjectArgument.{0} I ∧
    I.rlp = trivialFibrations C) ∧
  (∃ J : MorphismProperty C, MorphismProperty.HasSmallObjectArgument.{0} J ∧
    J.rlp = fibrations C)

/-- Assertion (A) for a functorial factorization `F` and an initial object `init`: for every
object `X : C`, writing `Q X = F.Z.obj (Arrow.mk (hinit.to X))` and
`q_init = F.p.app (Arrow.mk (hinit.to init))`, the map `Q η_X : Q init ⟶ Q X` equals
`q_init ≫ η_{Q X}`. -/
def SatisfiesAssertionA {C : Type 1} [LargeCategory C] {W₁ W₂ : MorphismProperty C}
    (F : MorphismProperty.FunctorialFactorizationData W₁ W₂)
    {init : C} (hinit : IsInitial init) : Prop :=
  ∀ X : C,
    F.Z.map (Arrow.homMk (𝟙 init) (hinit.to X) (hinit.hom_ext _ _)) =
      F.p.app (Arrow.mk (hinit.to init)) ≫ hinit.to (F.Z.obj (Arrow.mk (hinit.to X)))

theorem main :
    ∀ (C : Type 1) [LargeCategory C] [ModelCategory C],
      IsCofibrantlyGenerated C →
      MorphismProperty.HasFunctorialFactorization (cofibrations C) (trivialFibrations C) →
      MorphismProperty.HasFunctorialFactorization (trivialCofibrations C) (fibrations C) →
      ∀ (init : C) (hinit : IsInitial init),
        ∃ F : MorphismProperty.FunctorialFactorizationData (cofibrations C) (trivialFibrations C),
          SatisfiesAssertionA F hinit := by
  sorry

end OMA.S_mo_315699
